import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
set_option linter.unusedVariables false
namespace KyleElastic

/-- Parameters in the algebraic core: `n` is the number of informed speculators less one. -/
structure Core where
  n : ℝ
  m : ℝ
  rI : ℝ
  rU : ℝ
  tv : ℝ
  te : ℝ
  sz : ℝ
  ep : ℝ
  hn : 0 ≤ n
  hrI : 0 ≤ rI
  hrU : 0 ≤ rU
  htv : 0 < tv
  hte : 0 < te
  hsz : 0 < sz
  hep : 0 < ep

namespace Core
variable (P : Core)
noncomputable def f (b : ℝ) : ℝ := P.n*b^2/(P.n*b^2+P.sz)
noncomputable def g (b : ℝ) : ℝ := (P.n+1)*b^2/((P.n+1)*b^2+P.sz)
noncomputable def tI (b : ℝ) : ℝ := P.tv+P.te+P.n*P.te*P.f b
noncomputable def tU (b : ℝ) : ℝ := P.tv+(P.n+1)*P.te*P.g b
noncomputable def h (b : ℝ) : ℝ := 1-P.f b-b*P.rI/P.te
noncomputable def k (b : ℝ) : ℝ := P.h b-P.f b
/-- slope of the residual supply times `h` -/
noncomputable def r (b : ℝ) : ℝ := b*P.tI b/P.te
/-- `m * h * gU` -/
noncomputable def a (b : ℝ) : ℝ := P.r b*(1-P.n*P.k b)-P.ep*P.h b
noncomputable def G (b : ℝ) : ℝ := P.r b*(1+P.k b)
noncomputable def T (b : ℝ) : ℝ := P.G b-P.a b/P.m
/-- the last equation times `h^2` -/
noncomputable def H (b : ℝ) : ℝ :=
  P.a b/P.m*(P.tU b*P.h b+P.rU*P.T b)-P.T b*(P.tU b*P.h b-P.g b*P.tI b*(1+P.k b))

variable {P}
theorem dI (b : ℝ) : 0 < P.n*b^2+P.sz := by have := P.hn; have := P.hsz; positivity
theorem dU (b : ℝ) : 0 < (P.n+1)*b^2+P.sz := by have := P.hn; have := P.hsz; positivity
theorem f0 (b : ℝ) : 0 ≤ P.f b := by
  have := P.hn; exact div_nonneg (by positivity) (dI b).le
theorem f1 (b : ℝ) : P.f b < 1 := by
  rw [f, div_lt_one (dI b)]; linarith [P.hsz]
theorem g0 {b : ℝ} (hb : 0 < b) : 0 < P.g b := by
  have := P.hn; exact div_pos (by positivity) (dU b)
theorem g1 (b : ℝ) : P.g b < 1 := by
  rw [g, div_lt_one (dU b)]; linarith [P.hsz]
theorem tI0 (b : ℝ) : 0 < P.tI b := by
  have := f0 (P := P) b; have := P.hn; have := P.htv; have := P.hte; unfold tI; positivity
theorem g00 (b : ℝ) : 0 ≤ P.g b := by
  have := P.hn; exact div_nonneg (by positivity) (dU b).le
theorem tU0 (b : ℝ) : 0 < P.tU b := by
  have := g00 (P := P) b; have := P.hn; have := P.htv; have := P.hte; unfold tU; positivity
theorem r0 {b : ℝ} (hb : 0 < b) : 0 < P.r b := div_pos (mul_pos hb (tI0 b)) P.hte
theorem hk (b : ℝ) : P.h b = P.f b + P.k b := by unfold k; ring
theorem k_gt {b : ℝ} (hh : 0 < P.h b) : 0 < 1+P.k b := by
  have := f1 (P := P) b; have := hk (P := P) b; linarith

theorem f_mono {b c : ℝ} (hb : 0 < b) (hbc : b < c) : P.f b ≤ P.f c := by
  rw [f, f, div_le_div_iff₀ (dI b) (dI c)]
  have h2 : b^2 ≤ c^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg P.hn P.hsz.le)]
theorem g_mono {b c : ℝ} (hb : 0 < b) (hbc : b < c) : P.g b < P.g c := by
  rw [g, g, div_lt_div_iff₀ (dU b) (dU c)]
  have h2 : b^2 < c^2 := by nlinarith
  have hn1 : 0 < P.n+1 := by linarith [P.hn]
  nlinarith [mul_lt_mul_of_pos_left h2 (mul_pos hn1 P.hsz)]
theorem tI_mono {b c : ℝ} (hb : 0 < b) (hbc : b < c) : P.tI b ≤ P.tI c := by
  unfold tI
  have := mul_le_mul_of_nonneg_left (f_mono (P := P) hb hbc) (mul_nonneg P.hn P.hte.le)
  linarith
theorem h_anti {b c : ℝ} (hb : 0 < b) (hbc : b < c) : P.h c ≤ P.h b := by
  unfold h
  have h1 := f_mono (P := P) hb hbc
  have h2 : b*P.rI/P.te ≤ c*P.rI/P.te := by
    have := P.hrI; have := P.hte; gcongr
  linarith
theorem k_anti {b c : ℝ} (hb : 0 < b) (hbc : b < c) : P.k c ≤ P.k b := by
  unfold k; linarith [f_mono (P := P) hb hbc, h_anti (P := P) hb hbc]

/-- The residual slope `R = r/h` rises with `b`. -/
theorem R_mono {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hc : 0 < P.h c) :
    P.r b/P.h b < P.r c/P.h c := by
  have h1 : P.r b < P.r c := by
    unfold r; have := P.hte
    have : b*P.tI b < c*P.tI c := mul_lt_mul hbc (tI_mono hb hbc) (tI0 b) (hb.trans hbc).le
    gcongr
  have h2 := h_anti (P := P) hb hbc
  calc P.r b/P.h b ≤ P.r b/P.h c := by have := r0 (P := P) hb; gcongr
    _ < _ := by gcongr

/-- `G/b`, the total slope over the weight on the signal, does not fall with `b`. -/
theorem Gb_mono {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hc : 0 < P.h c) :
    P.G b/P.h b/b ≤ P.G c/P.h c/c := by
  have hhb : 0 < P.h b := hc.trans_le (h_anti hb hbc)
  have hc0 := hb.trans hbc
  have e : ∀ x : ℝ, 0 < x → 0 < P.h x →
      P.G x/P.h x/x = P.tI x/P.te*(1+(1-P.f x)/P.h x) := by
    intro x hx hh
    have := P.hte.ne'
    have hh' := hh.ne'
    have hx' := hx.ne'
    have e2 : 1+P.k x = P.h x+(1-P.f x) := by linarith [hk (P := P) x]
    unfold G r; rw [e2]; field_simp
  rw [e b hb hhb, e c hc0 hc]
  have h1 : (1-P.f b)/P.h b ≤ (1-P.f c)/P.h c := by
    rw [div_le_div_iff₀ hhb hc]
    have h3 : (1-P.f c)*(b*P.rI/P.te) ≤ (1-P.f b)*(c*P.rI/P.te) := by
      have a1 : b*P.rI/P.te ≤ c*P.rI/P.te := by have := P.hrI; have := P.hte; gcongr
      have a0 : 0 ≤ b*P.rI/P.te := by have := P.hrI; have := P.hte; positivity
      exact mul_le_mul (by linarith [f_mono (P := P) hb hbc]) a1 a0 (by linarith [f1 (P := P) b])
    unfold h; nlinarith
  have h2 := tI_mono (P := P) hb hbc
  have h4 : 0 ≤ (1-P.f b)/P.h b := div_nonneg (by linarith [f1 (P := P) b]) hhb.le
  have := P.hte; have := tI0 (P := P) c
  gcongr

/-- `(1 + n f)(1 + k) - N h = (1 - f)(1 - n k)`. -/
theorem key_identity (b : ℝ) :
    (1+P.n*P.f b)*(1+P.k b)-(P.n+1)*P.h b = (1-P.f b)*(1-P.n*P.k b) := by
  rw [hk]; ring

/-- Where `1 - n k ≥ 0`, the total slope is above `N b`. -/
theorem Gb_gt {b : ℝ} (hb : 0 < b) (hh : 0 < P.h b) (hx : 0 ≤ 1-P.n*P.k b) :
    P.n+1 < P.G b/P.h b/b := by
  have e : P.G b/P.h b/b = (P.tv/P.te+(1+P.n*P.f b))*(1+P.k b)/P.h b := by
    have := P.hte.ne'; have := hb.ne'; have := hh.ne'
    unfold G r tI; field_simp; ring
  rw [e, lt_div_iff₀ hh]
  have h1 := key_identity (P := P) b
  have h2 : 0 < P.tv/P.te*(1+P.k b) := mul_pos (div_pos P.htv P.hte) (k_gt hh)
  have h3 : 0 ≤ (1-P.f b)*(1-P.n*P.k b) := mul_nonneg (by linarith [f1 (P := P) b]) hx
  nlinarith

/-- `g (1 + k) ≤ h` where `n k ≥ 1`. -/
theorem g_small {b : ℝ} (hx : 1 ≤ P.n*P.k b) : P.g b*(1+P.k b) ≤ P.h b := by
  have hn : 0 < P.n := by
    rcases P.hn.eq_or_lt with h0 | h0
    · rw [← h0] at hx; linarith
    · exact h0
  have hk0 : 0 < P.k b := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hn.le (neg_nonneg.2 hc)]
  have h1 : P.g b*(1+P.k b)-P.h b = (b^2-P.k b*(P.n*b^2+P.sz))*P.sz/(((P.n+1)*b^2+P.sz)*(P.n*b^2+P.sz)) := by
    rw [hk]; unfold g f
    have := (dI (P := P) b).ne'; have := (dU (P := P) b).ne'
    field_simp; ring
  have h2 : (b^2-P.k b*(P.n*b^2+P.sz))*P.sz ≤ 0 := by
    have a1 : b^2 ≤ P.k b*(P.n*b^2) := by nlinarith [sq_nonneg b]
    have a2 := mul_pos hk0 P.hsz
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) P.hsz.le
  have h3 := div_nonpos_of_nonpos_of_nonneg h2 (mul_pos (dU (P := P) b) (dI (P := P) b)).le
  linarith

/-- A solution of the core system: `b` with positive slopes that solves the last equation. -/
def Sol (P : Core) (b : ℝ) : Prop := 0 < b ∧ 0 < P.h b ∧ 0 < P.T b ∧ P.H b = 0

/-- In a solution `1 - n k ≥ 0`. -/
theorem sol_X (hm : 1 ≤ P.m) {b : ℝ} (hs : P.Sol b) : 0 ≤ 1-P.n*P.k b := by
  obtain ⟨hb, hh, hT, hH⟩ := hs
  by_contra hc; push Not at hc
  have ha : P.a b/P.m < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by linarith)
    unfold a; nlinarith [mul_pos (r0 (P := P) hb) (neg_pos.2 hc), mul_pos P.hep hh]
  have h1 := g_small (P := P) (b := b) (by linarith)
  have h2 := key_identity (P := P) b
  have h3 : P.g b*P.tI b*(1+P.k b) < P.tU b*P.h b := by
    have e1 : P.tU b*P.h b-P.g b*P.tI b*(1+P.k b)
        = P.tv*(P.h b-P.g b*(1+P.k b)) - P.te*P.g b*((1-P.f b)*(1-P.n*P.k b)) := by
      rw [← h2]; unfold tU tI; ring
    have e2 : 0 < P.te*P.g b*((1-P.f b)*(P.n*P.k b-1)) :=
      mul_pos (mul_pos P.hte (g0 hb)) (mul_pos (by linarith [f1 (P := P) b]) (by linarith))
    have e3 : 0 ≤ P.tv*(P.h b-P.g b*(1+P.k b)) := mul_nonneg P.htv.le (by linarith)
    nlinarith
  have h4 : 0 < P.tU b*P.h b+P.rU*P.T b := by
    have := mul_pos (tU0 (P := P) b) hh; have := mul_nonneg P.hrU hT.le; linarith
  have h5 := mul_neg_of_neg_of_pos ha h4
  have h6 := mul_pos hT (sub_pos.2 h3)
  unfold H at hH; linarith

theorem T_ratio {b c : ℝ} (hm : 1 ≤ P.m) (hb : 0 < b) (hbc : b < c) (hc : 0 < P.h c) :
    P.T c/P.G c < P.T b/P.G b := by
  have hhb : 0 < P.h b := hc.trans_le (h_anti hb hbc)
  have hc0 := hb.trans hbc
  have hGb : 0 < P.G b := mul_pos (r0 hb) (k_gt hhb)
  have hGc : 0 < P.G c := mul_pos (r0 hc0) (k_gt hc)
  have hm0 : 0 < P.m := by linarith
  have e : ∀ x : ℝ, 0 < x → 0 < P.h x → P.T x/P.G x
      = 1-((1-P.n*P.k x)/(1+P.k x)-P.ep/(P.G x/P.h x))/P.m := by
    intro x hx hh
    have h1 := (r0 (P := P) hx).ne'; have h2 := (k_gt hh).ne'; have h3 := hh.ne'; have h4 := hm0.ne'
    unfold T a G; field_simp
  rw [e b hb hhb, e c hc0 hc]
  have hk1 := k_anti (P := P) hb hbc
  have h1 : (1-P.n*P.k b)/(1+P.k b) ≤ (1-P.n*P.k c)/(1+P.k c) := by
    rw [div_le_div_iff₀ (k_gt hhb) (k_gt hc)]
    nlinarith [mul_nonneg (by linarith [P.hn] : (0:ℝ) ≤ P.n+1) (sub_nonneg.2 hk1)]
  have hG : P.G b/P.h b < P.G c/P.h c := by
    have h2 := Gb_mono (P := P) hb hbc hc
    have h3 : 0 < P.G b/P.h b := div_pos hGb hhb
    have h4 : 0 < P.G b/P.h b/b := div_pos h3 hb
    calc P.G b/P.h b = b*(P.G b/P.h b/b) := by field_simp
      _ < c*(P.G b/P.h b/b) := by gcongr
      _ ≤ c*(P.G c/P.h c/c) := by gcongr
      _ = _ := by field_simp
  have h5 : P.ep/(P.G c/P.h c) < P.ep/(P.G b/P.h b) := by
    have := P.hep; have : 0 < P.G b/P.h b := div_pos hGb hhb; gcongr
  have h6 : ((1-P.n*P.k b)/(1+P.k b)-P.ep/(P.G b/P.h b))/P.m
      < ((1-P.n*P.k c)/(1+P.k c)-P.ep/(P.G c/P.h c))/P.m := by gcongr ?_/_; linarith
  linarith

/-- `m gU + ep = R (1 - n k)` rises with `b` where it is not negative. -/
theorem gU_mono {b c : ℝ} (hb : 0 < b) (hbc : b < c) (hc : 0 < P.h c) (hx : 0 ≤ 1-P.n*P.k b) :
    P.a b/P.h b ≤ P.a c/P.h c := by
  have hhb : 0 < P.h b := hc.trans_le (h_anti hb hbc)
  have e : ∀ x, 0 < P.h x → P.a x/P.h x = P.r x/P.h x*(1-P.n*P.k x)-P.ep := by
    intro x hh; have := hh.ne'; unfold a; field_simp
  rw [e b hhb, e c hc]
  have h1 := R_mono (P := P) hb hbc hc
  have h2 : 1-P.n*P.k b ≤ 1-P.n*P.k c := by
    have := mul_le_mul_of_nonneg_left (k_anti (P := P) hb hbc) P.hn; linarith
  have h3 : 0 < P.r b/P.h b := div_pos (r0 hb) hhb
  have := mul_le_mul h1.le h2 hx (h3.trans h1).le
  linarith

/-- **Uniqueness in the core.** -/
theorem sol_unique_lt (hm : 1 ≤ P.m) {b c : ℝ} (hs : P.Sol b) (ht : P.Sol c) (hbc : b < c) : False := by
  have hX := sol_X hm hs
  obtain ⟨hb, hhb, hTb, hHb⟩ := hs
  obtain ⟨hc0, hhc, hTc, hHc⟩ := ht
  have hm0 : 0 < P.m := by linarith
  -- q = gU/T
  set q : ℝ → ℝ := fun x => P.a x/P.m/P.T x with hq
  have e : ∀ x, 0 < x → 0 < P.h x → 0 < P.T x → P.H x = 0 →
      P.tv*(q x-1)+P.g x*P.te*(P.G x/P.h x/x-(P.n+1)*(1-q x))+P.rU*(P.a x/P.h x/P.m) = 0 := by
    intro x hx hh hT hH
    have h1 : P.H x/(P.h x*P.T x) = 0 := by rw [hH, zero_div]
    rw [← h1]
    have h2 := hx.ne'; have h3 := hh.ne'; have h4 := hT.ne'; have h5 := hm0.ne'; have h6 := P.hte.ne'
    have e1 : P.G x/P.h x/x = P.tI x*(1+P.k x)/(P.te*P.h x) := by unfold G r; field_simp
    rw [e1, hq]; unfold H tU; field_simp; ring
  have Eb := e b hb hhb hTb hHb
  have Ec := e c hc0 hhc hTc hHc
  have hGb : 0 < P.G b := mul_pos (r0 hb) (k_gt hhb)
  have hGc : 0 < P.G c := mul_pos (r0 hc0) (k_gt hhc)
  have hqe : ∀ x, 0 < P.T x → 0 < P.G x → q x = 1/(P.T x/P.G x)-1 := by
    intro x hT hG
    have h1 : P.a x/P.m = P.G x-P.T x := by unfold T; ring
    have := hT.ne'; have := hG.ne'
    simp only [hq, h1]; field_simp
  have hqlt : q b < q c := by
    rw [hqe b hTb hGb, hqe c hTc hGc]
    have h1 := T_ratio hm hb hbc hhc
    have h2 : 0 < P.T c/P.G c := div_pos hTc hGc
    have := one_div_lt_one_div_of_lt h2 h1
    linarith
  have hgU : P.a b/P.h b/P.m ≤ P.a c/P.h c/P.m := by
    have := gU_mono hb hbc hhc hX; gcongr
  have hGm := Gb_mono hb hbc hhc
  have hn1 : 0 < P.n+1 := by linarith [P.hn]
  have hKb : 0 < P.G b/P.h b/b-(P.n+1)*(1-q b) := by
    rcases le_or_gt (q b) 0 with h0 | h0
    · have h1 : P.a b/P.h b/P.m ≤ 0 := by
        have h2 : P.a b/P.m ≤ 0 := by
          by_contra hh; push Not at hh
          exact absurd (div_pos hh hTb) (not_lt.2 h0)
        have : P.a b/P.h b/P.m = P.a b/P.m/P.h b := by field_simp
        rw [this]; exact div_nonpos_of_nonpos_of_nonneg h2 hhb.le
      have h3 := mul_nonneg P.hrU (neg_nonneg.2 h1)
      have h4 : 0 < P.tv*(1-q b) := mul_pos P.htv (by linarith)
      have h5 : 0 < P.g b*P.te*(P.G b/P.h b/b-(P.n+1)*(1-q b)) := by nlinarith
      exact (pos_iff_pos_of_mul_pos h5).1 (mul_pos (g0 hb) P.hte)
    · have := Gb_gt hb hhb hX
      nlinarith [mul_pos hn1 h0]
  have hK : P.G b/P.h b/b-(P.n+1)*(1-q b) < P.G c/P.h c/c-(P.n+1)*(1-q c) := by
    nlinarith [mul_lt_mul_of_pos_left hqlt hn1]
  have h1 : P.g b*P.te*(P.G b/P.h b/b-(P.n+1)*(1-q b)) < P.g c*P.te*(P.G c/P.h c/c-(P.n+1)*(1-q c)) :=
    mul_lt_mul (mul_lt_mul_of_pos_right (g_mono hb hbc) P.hte) hK.le hKb
      (mul_pos (g0 hc0) P.hte).le
  have h2 := mul_lt_mul_of_pos_left hqlt P.htv
  have h3 := mul_le_mul_of_nonneg_left hgU P.hrU
  linarith

theorem sol_unique (hm : 1 ≤ P.m) {b c : ℝ} (hs : P.Sol b) (ht : P.Sol c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact (sol_unique_lt hm hs ht h).elim
  · exact h
  · exact (sol_unique_lt hm ht hs h).elim

/-! ### Existence in the core -/
variable {P : Core}
theorem cont_f : Continuous P.f := by
  have h1 : Continuous (fun b : ℝ => P.n*b^2) := by fun_prop
  have h2 : Continuous (fun b : ℝ => P.n*b^2+P.sz) := by fun_prop
  exact h1.div h2 (fun b => (dI b).ne')
theorem cont_g : Continuous P.g := by
  have h1 : Continuous (fun b : ℝ => (P.n+1)*b^2) := by fun_prop
  have h2 : Continuous (fun b : ℝ => (P.n+1)*b^2+P.sz) := by fun_prop
  exact h1.div h2 (fun b => (dU b).ne')
theorem cont_tI : Continuous P.tI := by unfold tI; have := cont_f (P := P); fun_prop
theorem cont_tU : Continuous P.tU := by unfold tU; have := cont_g (P := P); fun_prop
theorem cont_h : Continuous P.h := by unfold h; have := cont_f (P := P); fun_prop
theorem cont_k : Continuous P.k := by
  unfold k; have := cont_f (P := P); have := cont_h (P := P); fun_prop
theorem cont_r : Continuous P.r := by unfold r; have := cont_tI (P := P); fun_prop
theorem cont_a : Continuous P.a := by
  unfold a; have := cont_r (P := P); have := cont_k (P := P); have := cont_h (P := P); fun_prop
theorem cont_G : Continuous P.G := by
  unfold G; have := cont_r (P := P); have := cont_k (P := P); fun_prop
theorem cont_T : Continuous P.T := by
  unfold T; have := cont_G (P := P); have := cont_a (P := P); fun_prop
/-- the part of the last equation that belongs to `T` -/
noncomputable def D (P : Core) (b : ℝ) : ℝ := P.g b*P.tI b*(1+P.k b)-P.tU b*P.h b
theorem cont_D : Continuous P.D := by
  unfold D; have := cont_g (P := P); have := cont_tI (P := P); have := cont_k (P := P)
  have := cont_tU (P := P); have := cont_h (P := P); fun_prop
theorem cont_H : Continuous P.H := by
  unfold H; have := cont_g (P := P); have := cont_tI (P := P); have := cont_k (P := P)
  have := cont_tU (P := P); have := cont_h (P := P); have := cont_T (P := P)
  have := cont_a (P := P); fun_prop
theorem h_zero : P.h 0 = 1 := by simp [h, f]
theorem a_zero : P.a 0 = -P.ep := by simp [a, r, h_zero]
theorem T_zero : P.T 0 = P.ep/P.m := by simp [T, G, r, a_zero, neg_div]
theorem H_zero (hm : 1 ≤ P.m) : P.H 0 < 0 := by
  have hm0 : 0 < P.m := by linarith
  have e : P.H 0 = -(P.ep/P.m*(P.tv+P.rU*(P.ep/P.m))+P.ep/P.m*P.tv) := by
    unfold H; rw [a_zero, T_zero, h_zero]; simp [tU, g]; ring
  rw [e]
  have h1 : 0 < P.ep/P.m := div_pos P.hep hm0
  have h2 := mul_nonneg P.hrU h1.le
  have h3 := P.htv
  have : 0 < P.ep/P.m*(P.tv+P.rU*(P.ep/P.m))+P.ep/P.m*P.tv := by positivity
  linarith

/-- A point where `h`, `a` and `D` are all positive. -/
theorem exists_good (P : Core) : ∃ c, 0 < c ∧ 0 < P.h c ∧ 0 < P.a c ∧ 0 < P.D c := by
  have htv := P.htv; have hte := P.hte; have hsz := P.hsz; have hep := P.hep; have hn := P.hn
  rcases P.hrI.eq_or_lt with h0 | hrI
  · -- risk neutral informed speculators: `h = 1 - f`
    set c := 1+P.ep+P.sz/P.n+P.sz with hc
    have hd : 0 ≤ P.sz/P.n := div_nonneg hsz.le hn
    have hc1 : 1 ≤ c := by linarith
    have hc0 : 0 < c := by linarith
    have hcc : c ≤ c^2 := by nlinarith
    have hh : P.h c = 1-P.f c := by unfold h; rw [← h0]; ring
    have hhp : 0 < P.h c := by rw [hh]; linarith [f1 (P := P) c]
    have hk' : P.k c = 1-2*P.f c := by unfold k; rw [hh]; ring
    have hg : 1/2 ≤ P.g c := by
      rw [g, div_le_div_iff₀ (by norm_num) (dU c)]; nlinarith [mul_nonneg hn (sq_nonneg c)]
    have hf : 0 ≤ P.n*(2*P.f c-1) := by
      rcases hn.eq_or_lt with h2 | h2
      · rw [← h2]; simp
      · refine mul_nonneg h2.le ?_
        have h3 : P.sz ≤ P.n*c^2 := by
          have h4 : P.sz/P.n ≤ c^2 := by linarith
          rw [div_le_iff₀ h2] at h4; linarith
        have : 1/2 ≤ P.f c := by
          rw [f, div_le_div_iff₀ (by norm_num) (dI c)]; nlinarith
        linarith
    refine ⟨c, hc0, hhp, ?_, ?_⟩
    · have hr : c ≤ P.r c := by
        unfold r; rw [le_div_iff₀ hte]
        have h1 : P.te ≤ P.tI c := by
          have := mul_nonneg (mul_nonneg hn hte.le) (f0 (P := P) c); unfold tI; linarith
        nlinarith
      have h1 : P.h c ≤ 1 := by rw [hh]; linarith [f0 (P := P) c]
      unfold a; rw [hk']
      nlinarith [mul_nonneg (r0 (P := P) hc0).le hf]
    · have e : P.D c = P.h c*(P.tv*(2*P.g c-1)+P.te*P.g c*(1+P.n*(2*P.f c-1))) := by
        unfold D tI tU; rw [hk', hh]; ring
      rw [e]
      refine mul_pos hhp ?_
      have h1 := mul_nonneg htv.le (by linarith : (0:ℝ) ≤ 2*P.g c-1)
      have h2 : 0 < P.te*P.g c*(1+P.n*(2*P.f c-1)) :=
        mul_pos (mul_pos hte (by linarith)) (by linarith)
      linarith
  · -- risk averse: just before the point where `h` vanishes
    have hx : 0 < P.te/P.rI := div_pos hte hrI
    have h1 : P.h (P.te/P.rI) ≤ 0 := by
      have : P.te/P.rI*P.rI/P.te = 1 := by field_simp
      unfold h; rw [this]; linarith [f0 (P := P) (P.te/P.rI)]
    obtain ⟨x, hxm, hx0⟩ := intermediate_value_Icc' hx.le (cont_h (P := P)).continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h1, by rw [h_zero]; norm_num⟩)
    have hxp : 0 < x := by
      rcases hxm.1.eq_or_lt with h2 | h2
      · rw [← h2, h_zero] at hx0; norm_num at hx0
      · exact h2
    have hkx : P.k x = -P.f x := by unfold k; rw [hx0]; ring
    have hax : 0 < P.a x := by
      unfold a; rw [hkx, hx0]
      have := mul_nonneg hn (f0 (P := P) x)
      have := mul_pos (r0 (P := P) hxp) (by linarith : 0 < 1-P.n*(-P.f x))
      linarith
    have hDx : 0 < P.D x := by
      unfold D; rw [hkx, hx0]
      have := mul_pos (mul_pos (g0 (P := P) hxp) (tI0 (P := P) x))
        (by linarith [f1 (P := P) x] : 0 < 1+-P.f x)
      linarith
    have ev := (((cont_a (P := P)).tendsto x).eventually (lt_mem_nhds hax)).and
      (((cont_D (P := P)).tendsto x).eventually (lt_mem_nhds hDx))
    obtain ⟨l, u, hu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ev
    set c := max (x/2) ((l+x)/2) with hc
    have hcx : c < x := max_lt (by linarith) (by linarith [hu.1])
    have hc0 : 0 < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hcl : l < c := lt_of_lt_of_le (by linarith [hu.1]) (le_max_right _ _)
    have hm := hsub ⟨hcl, hcx.trans hu.2⟩
    refine ⟨c, hc0, ?_, hm.1, hm.2⟩
    have h2 : c*P.rI/P.te < x*P.rI/P.te := by gcongr
    have h3 := f_mono (P := P) hc0 hcx
    have h4 : P.h x = 1-P.f x-x*P.rI/P.te := rfl
    unfold h; linarith

theorem sol_exists (hm : 1 ≤ P.m) : ∃ b, P.Sol b := by
  have hm0 : 0 < P.m := by linarith
  obtain ⟨c, hc0, hhc, hac, hDc⟩ := exists_good P
  -- a point with `h > 0`, `T ≥ 0`, `H > 0`
  obtain ⟨d, hd0, hhd, hTd, hHd⟩ : ∃ d, 0 < d ∧ 0 < P.h d ∧ 0 ≤ P.T d ∧ 0 < P.H d := by
    rcases lt_or_ge 0 (P.T c) with hT | hT
    · refine ⟨c, hc0, hhc, hT.le, ?_⟩
      have e : P.H c = P.a c/P.m*(P.tU c*P.h c+P.rU*P.T c)+P.T c*P.D c := by unfold H D; ring
      rw [e]
      have h1 := mul_pos (tU0 (P := P) c) hhc
      have h2 := mul_nonneg P.hrU hT.le
      have h3 := mul_pos (div_pos hac hm0) (by linarith : 0 < P.tU c*P.h c+P.rU*P.T c)
      have := mul_pos hT hDc
      linarith
    · have hT0 : 0 < P.T 0 := by rw [T_zero]; exact div_pos P.hep hm0
      obtain ⟨d, hdm, hd⟩ := intermediate_value_Icc' hc0.le (cont_T (P := P)).continuousOn
        (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hT, hT0.le⟩)
      have hd0 : 0 < d := by
        rcases hdm.1.eq_or_lt with h2 | h2
        · rw [← h2] at hd; linarith
        · exact h2
      have hhd : 0 < P.h d := by
        rcases hdm.2.eq_or_lt with h2 | h2
        · rw [h2]; exact hhc
        · exact hhc.trans_le (h_anti hd0 h2)
      refine ⟨d, hd0, hhd, hd.ge, ?_⟩
      have h1 : P.a d/P.m = P.G d := by have h2 : P.T d = P.G d-P.a d/P.m := rfl; linarith
      have e : P.H d = P.G d*(P.tU d*P.h d) := by unfold H; rw [h1, hd]; ring
      rw [e]
      exact mul_pos (mul_pos (r0 hd0) (k_gt hhd)) (mul_pos (tU0 d) hhd)
  obtain ⟨b, hbm, hb⟩ := intermediate_value_Icc hd0.le (cont_H (P := P)).continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨(H_zero hm).le, hHd.le⟩)
  have hb0 : 0 < b := by
    rcases hbm.1.eq_or_lt with h2 | h2
    · have := H_zero (P := P) hm; rw [← h2] at hb; linarith
    · exact h2
  have hbd : b < d := by
    rcases hbm.2.eq_or_lt with h2 | h2
    · rw [h2] at hb; linarith
    · exact h2
  have hhb := hhd.trans_le (h_anti (P := P) hb0 hbd)
  refine ⟨b, hb0, hhb, ?_, hb⟩
  have h1 := T_ratio hm hb0 hbd hhd
  have h2 : 0 ≤ P.T d/P.G d := div_nonneg hTd (mul_pos (r0 hd0) (k_gt hhd)).le
  have h3 : 0 < P.G b := mul_pos (r0 hb0) (k_gt hhb)
  have h4 : 0 < P.T b/P.G b := h2.trans_lt h1
  have := mul_pos h4 h3
  rwa [div_mul_cancel₀ _ h3.ne'] at this

/-- The core system when there is no uninformed speculator. -/
def Sol0 (P : Core) (b : ℝ) : Prop := 0 < b ∧ 0 < P.h b ∧ P.a b = 0

theorem sol0_exists (P : Core) : ∃ b, P.Sol0 b := by
  obtain ⟨c, hc0, hhc, hac, -⟩ := exists_good P
  have hep := P.hep
  obtain ⟨b, hbm, hb⟩ := intermediate_value_Icc hc0.le (cont_a (P := P)).continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by rw [a_zero]; linarith, hac.le⟩)
  have hb0 : 0 < b := by
    rcases hbm.1.eq_or_lt with h2 | h2
    · rw [← h2, a_zero] at hb; linarith
    · exact h2
  refine ⟨b, hb0, ?_, hb⟩
  rcases hbm.2.eq_or_lt with h2 | h2
  · rw [h2]; exact hhc
  · exact hhc.trans_le (h_anti hb0 h2)

theorem sol0_lt {b c : ℝ} (hs : P.Sol0 b) (ht : P.Sol0 c) (hbc : b < c) : False := by
  obtain ⟨hb, hhb, hab⟩ := hs
  obtain ⟨hc, hhc, hac⟩ := ht
  have e : ∀ x, 0 < P.h x → P.a x = 0 → P.r x/P.h x*(1-P.n*P.k x) = P.ep := by
    intro x hh ha; have := hh.ne'; unfold a at ha; field_simp; linarith
  have eb := e b hhb hab
  have ec := e c hhc hac
  have h1 := R_mono (P := P) hb hbc hhc
  have h3 : 0 < P.r b/P.h b := div_pos (r0 hb) hhb
  have hX : 0 < 1-P.n*P.k b := by
    by_contra h; push Not at h
    have := mul_nonneg h3.le (neg_nonneg.2 h); have := P.hep; linarith
  have h2 : 1-P.n*P.k b ≤ 1-P.n*P.k c := by
    have := mul_le_mul_of_nonneg_left (k_anti (P := P) hb hbc) P.hn; linarith
  have := mul_lt_mul h1 h2 hX (h3.trans h1).le
  linarith

theorem sol0_unique {b c : ℝ} (hs : P.Sol0 b) (ht : P.Sol0 c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact (sol0_lt hs ht h).elim
  · exact h
  · exact (sol0_lt ht hs h).elim

/-! ### From the first order conditions to the core -/

theorem soc_neg {t X ρ : ℝ} (ht : 0 < t) (hX : X < 0) (h : 0 ≤ 1/X+ρ/(2*t)) : 2*t+ρ*X ≤ 0 := by
  have e : 1/X+ρ/(2*t) = (2*t+ρ*X)/(X*(2*t)) := by have := hX.ne; field_simp
  rw [e] at h
  by_contra hc; push Not at hc
  have := div_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos hX (by linarith : 0 < 2*t))
  linarith

/-- What the conditions of the informed speculators say, whatever the sign of `R`. -/
theorem informed {b R gI : ℝ} (hR : R ≠ 0) (hs : 0 ≤ 1/R+P.rI/(2*P.tI b))
    (e1 : b*(P.tI b+P.rI*R) = P.te*(1-P.f b)*R) (e2 : gI = b*P.tI b/P.te-P.f b*R) :
    0 < b ∧ R*P.h b = P.r b ∧ gI = P.k b*R ∧ (R < 0 → -1 ≤ P.k b ∧ P.k b < 0) := by
  have ht := tI0 (P := P) b
  have hte := P.hte
  have hf : 0 < 1-P.f b := by linarith [f1 (P := P) b]
  have hb : 0 < b := by
    rcases lt_or_gt_of_ne hR with h | h
    · have h1 := soc_neg ht h hs
      have h2 : P.te*(1-P.f b)*R < 0 := mul_neg_of_pos_of_neg (mul_pos hte hf) h
      by_contra hc; push Not at hc
      have := mul_nonneg_of_nonpos_of_nonpos hc (by linarith : P.tI b+P.rI*R ≤ 0)
      linarith
    · have h1 : 0 < P.tI b+P.rI*R := by have := mul_nonneg P.hrI h.le; linarith
      have h2 := mul_pos (mul_pos hte hf) h
      rw [← e1] at h2
      exact (pos_iff_pos_of_mul_pos h2).2 h1
  have e3 : R*P.h b = P.r b := by
    unfold h r; have := hte.ne'; field_simp; linarith
  have e4 : gI = P.k b*R := by
    have : P.k b*R = R*P.h b-P.f b*R := by unfold k; ring
    rw [this, e3, e2, r]
  refine ⟨hb, e3, e4, fun h => ?_⟩
  have h1 := soc_neg ht h hs
  have hr := r0 (P := P) hb
  have hh : P.h b < 0 := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg h.le hc; linarith
  have h2 : P.te*(1-P.f b)*R ≤ P.te*(-P.h b)*R := by
    have h3 : P.te*(R*P.h b) = b*P.tI b := by rw [e3, r]; field_simp
    have h4 : b*(P.tI b+P.rI*R) ≤ b*(-P.tI b) := by gcongr; linarith
    nlinarith
  have h3 : -P.h b ≤ 1-P.f b := by
    by_contra hc; push Not at hc
    have h5 := mul_lt_mul_of_pos_left hc hte
    have := mul_lt_mul_of_neg_right h5 h
    linarith
  unfold k
  constructor <;> linarith [f0 (P := P) b]

theorem G_lt {b R gI G : ℝ} (hb : 0 < b) (hR : R < 0) (e4 : gI = P.k b*R) (hk1 : -1 ≤ P.k b)
    (hG : G = gI+R) (hG0 : G ≠ 0) : G < 0 := by
  have : G = R*(1+P.k b) := by rw [hG, e4]; ring
  refine lt_of_le_of_ne ?_ hG0
  rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hR.le (by linarith)

/-- With no uninformed speculator: `R > 0` and `b` solves the core. -/
theorem to_core0 {b R gI G : ℝ} (hR : R ≠ 0) (hs : 0 ≤ 1/R+P.rI/(2*P.tI b))
    (e1 : b*(P.tI b+P.rI*R) = P.te*(1-P.f b)*R) (e2 : gI = b*P.tI b/P.te-P.f b*R)
    (hG : G = gI+R) (hGN : G = (P.n+1)*gI+P.ep) :
    0 < R ∧ P.Sol0 b ∧ gI = P.k b*(P.r b/P.h b) := by
  obtain ⟨hb, e3, e4, hneg⟩ := informed hR hs e1 e2
  have hep := P.hep
  have e5 : R*(1-P.n*P.k b) = P.ep := by rw [e4] at hG hGN; linarith
  have hRp : 0 < R := by
    rcases lt_or_gt_of_ne hR with h | h
    · obtain ⟨-, h2⟩ := hneg h
      have := mul_nonneg P.hn (neg_nonneg.2 h2.le)
      have := mul_neg_of_neg_of_pos h (by linarith : 0 < 1-P.n*P.k b)
      linarith
    · exact h
  have hr := r0 (P := P) hb
  have hh : 0 < P.h b := by rw [← e3] at hr; exact (pos_iff_pos_of_mul_pos hr).1 hRp
  refine ⟨hRp, ⟨hb, hh, ?_⟩, ?_⟩
  · unfold a; rw [← e3, ← e5]; ring
  · rw [e4, ← e3]; field_simp

theorem f_le_g (b : ℝ) : P.f b ≤ P.g b := by
  rw [f, g, div_le_div_iff₀ (dI b) (dU b)]; nlinarith [mul_nonneg P.hsz.le (sq_nonneg b)]

/-- With uninformed speculators: all slopes have the right sign and `b` solves the core. -/
theorem to_core (hm : 1 ≤ P.m) {b R gI gU G T : ℝ} (hR : R ≠ 0)
    (hs : 0 ≤ 1/R+P.rI/(2*P.tI b))
    (e1 : b*(P.tI b+P.rI*R) = P.te*(1-P.f b)*R) (e2 : gI = b*P.tI b/P.te-P.f b*R)
    (hG : G = gI+R) (hGN : G = (P.n+1)*gI+P.m*gU+P.ep) (hG0 : G ≠ 0)
    (hT : G = gU+T) (hT0 : T ≠ 0) (hsU : 0 ≤ 1/T+P.rU/(2*P.tU b))
    (e3 : gU*(P.tU b+P.rU*T) = T*(P.tU b-P.te*P.g b/b*G)) :
    0 < R ∧ 0 < T ∧ P.Sol b ∧ gI = P.k b*(P.r b/P.h b) ∧ gU = P.a b/(P.m*P.h b) := by
  obtain ⟨hb, e4, e5, hneg⟩ := informed hR hs e1 e2
  have hep := P.hep; have hte := P.hte; have htv := P.htv; have hn := P.hn
  have hm0 : 0 < P.m := by linarith
  have htU := tU0 (P := P) b
  have hgb : 0 < P.te*P.g b/b := div_pos (mul_pos hte (g0 hb)) hb
  have hgU : P.m*gU = R*(1-P.n*P.k b)-P.ep := by
    have h1 := hG; rw [hGN, e5] at h1; linarith
  have hRp : 0 < R := by
    rcases lt_or_gt_of_ne hR with h | h
    · exfalso
      obtain ⟨hk1, hk2⟩ := hneg h
      have hGn := G_lt hb h e5 hk1 hG hG0
      have h1 := mul_nonneg hn (neg_nonneg.2 hk2.le)
      have h2 := mul_neg_of_neg_of_pos h (by linarith : 0 < 1-P.n*P.k b)
      have hgn : gU < 0 := by
        by_contra hc; push Not at hc; have := mul_nonneg hm0.le hc; linarith
      have h3 : 0 < P.tU b-P.te*P.g b/b*G := by
        have := mul_neg_of_pos_of_neg hgb hGn; linarith
      rcases lt_or_gt_of_ne hT0 with hT1 | hT1
      · have h4 := soc_neg htU hT1 hsU
        have h5 := mul_pos_of_neg_of_neg hgn (by linarith : P.tU b+P.rU*T < 0)
        have h6 := mul_neg_of_neg_of_pos hT1 h3
        linarith
      · have h4 := mul_nonneg P.hrU hT1.le
        have h5 := mul_neg_of_neg_of_pos hgn (by linarith : 0 < P.tU b+P.rU*T)
        have h6 := mul_pos hT1 h3
        linarith
    · exact h
  have hr := r0 (P := P) hb
  have hh : 0 < P.h b := by rw [← e4] at hr; exact (pos_iff_pos_of_mul_pos hr).1 hRp
  have hk1 := k_gt (P := P) hh
  have hGe : G = R*(1+P.k b) := by rw [hG, e5]; ring
  have hGp : 0 < G := by rw [hGe]; exact mul_pos hRp hk1
  have eK : P.te*P.g b/b*G*P.h b = P.g b*P.tI b*(1+P.k b) := by
    have : P.te*P.g b/b*G*P.h b = P.te*P.g b/b*(R*P.h b)*(1+P.k b) := by rw [hGe]; ring
    rw [this, e4, r]; field_simp
  have hTp : 0 < T := by
    rcases lt_or_gt_of_ne hT0 with hT1 | hT1
    · exfalso
      have h4 := soc_neg htU hT1 hsU
      have hgp : 0 < gU := by linarith
      have h5 := mul_neg_of_pos_of_neg hgp (by linarith : P.tU b+P.rU*T < 0)
      rw [e3] at h5
      have h6 : 0 < P.tU b-P.te*P.g b/b*G := by
        by_contra hc; push Not at hc
        have := mul_nonneg_of_nonpos_of_nonpos hT1.le hc; linarith
      -- hence `k > 0`
      have hk0 : 0 < P.k b := by
        by_contra hc; push Not at hc
        have hf0 : 0 < P.f b := by have := hk (P := P) b; linarith
        have h7 : P.g b*P.tI b*(1+P.k b) < P.tU b*P.h b := by
          rw [← eK]; have := mul_pos h6 hh; linarith
        have h8 : P.h b ≤ P.f b*(1+P.k b) := by
          have := mul_nonneg (neg_nonneg.2 hc) (by linarith [f1 (P := P) b] : 0 ≤ 1-P.f b)
          rw [hk]; linarith
        have h9 : P.g b*P.tI b < P.tU b*P.f b := by
          have : P.g b*P.tI b*(1+P.k b) < P.tU b*P.f b*(1+P.k b) := by
            have := mul_le_mul_of_nonneg_left h8 htU.le; linarith
          exact lt_of_mul_lt_mul_right this hk1.le
        have h10 : P.g b*P.tI b-P.tU b*P.f b
            = P.tv*(P.g b-P.f b)+P.te*P.g b*(1-P.f b) := by unfold tI tU; ring
        have h11 := mul_nonneg htv.le (sub_nonneg.2 (f_le_g (P := P) b))
        have h12 := mul_pos (mul_pos hte (g0 (P := P) hb)) (by linarith [f1 (P := P) b] : 0 < 1-P.f b)
        linarith
      have h7 : 0 < gI := by rw [e5]; exact mul_pos hk0 hRp
      have h8 : T = (P.n+1)*gI+(P.m-1)*gU+P.ep := by linarith
      have h9 := mul_pos (by linarith : 0 < P.n+1) h7
      have h10 := mul_nonneg (by linarith : 0 ≤ P.m-1) hgp.le
      linarith
    · exact hT1
  have hau : P.a b = P.m*gU*P.h b := by rw [hgU]; unfold a; rw [← e4]; ring
  have ham : P.a b/P.m = gU*P.h b := by rw [hau]; field_simp
  have hGc : P.G b = G*P.h b := by unfold Core.G; rw [← e4, hGe]; ring
  have hTc : P.T b = T*P.h b := by unfold Core.T; rw [ham, hGc, hT]; ring
  refine ⟨hRp, hTp, ⟨hb, hh, ?_, ?_⟩, ?_, ?_⟩
  · rw [hTc]; exact mul_pos hTp hh
  · have : P.H b = P.h b^2*(gU*(P.tU b+P.rU*T)-T*(P.tU b-P.te*P.g b/b*G)) := by
      unfold H; rw [ham, hTc, ← eK]; ring
    rw [this, e3]; ring
  · rw [e5, ← e4]; field_simp
  · rw [hau]; field_simp

/-- The converse: a solution of the core gives slopes with all the conditions. -/
theorem of_core0 {b : ℝ} (hs : P.Sol0 b) : ∃ R gI, 0 < R ∧
    b*(P.tI b+P.rI*R) = P.te*(1-P.f b)*R ∧ gI = b*P.tI b/P.te-P.f b*R ∧
    gI+R = (P.n+1)*gI+P.ep ∧ 0 < gI+R := by
  obtain ⟨hb, hh, ha⟩ := hs
  have hte := P.hte
  have e3 : P.r b/P.h b*P.h b = P.r b := div_mul_cancel₀ _ hh.ne'
  have hR : 0 < P.r b/P.h b := div_pos (r0 hb) hh
  set R := P.r b/P.h b with hRd
  have e2 : b*P.tI b/P.te-P.f b*R = P.k b*R := by
    have : P.k b*R = R*P.h b-P.f b*R := by unfold k; ring
    rw [this, e3, r]
  refine ⟨R, P.k b*R, hR, ?_, e2.symm, ?_, ?_⟩
  · have h1 : P.te*(R*P.h b) = b*P.tI b := by rw [e3, r]; field_simp
    have h2 : P.te*(R*P.h b) = P.te*(1-P.f b)*R-b*P.rI*R := by unfold h; field_simp
    linarith
  · have h1 : (R*(1-P.n*P.k b)-P.ep)*P.h b = 0 := by rw [← ha, a, ← e3]; ring
    have := (mul_eq_zero.1 h1).resolve_right hh.ne'
    linarith
  · have := mul_pos hR (k_gt hh); linarith

theorem of_core (hm : 1 ≤ P.m) {b : ℝ} (hs : P.Sol b) : ∃ R gI gU T, 0 < R ∧ 0 < T ∧
    b*(P.tI b+P.rI*R) = P.te*(1-P.f b)*R ∧ gI = b*P.tI b/P.te-P.f b*R ∧
    gI+R = (P.n+1)*gI+P.m*gU+P.ep ∧ 0 < gI+R ∧ gI+R = gU+T ∧
    gU*(P.tU b+P.rU*T) = T*(P.tU b-P.te*P.g b/b*(gI+R)) := by
  obtain ⟨hb, hh, hTb, hH⟩ := hs
  have hte := P.hte
  have hm0 : 0 < P.m := by linarith
  have e3 : P.r b/P.h b*P.h b = P.r b := div_mul_cancel₀ _ hh.ne'
  have hR : 0 < P.r b/P.h b := div_pos (r0 hb) hh
  set R := P.r b/P.h b with hRd
  have e2 : b*P.tI b/P.te-P.f b*R = P.k b*R := by
    have : P.k b*R = R*P.h b-P.f b*R := by unfold k; ring
    rw [this, e3, r]
  set gU := P.a b/P.m/P.h b with hgU
  have hau : P.a b/P.m = gU*P.h b := (div_mul_cancel₀ _ hh.ne').symm
  have hGc : P.G b = (P.k b*R+R)*P.h b := by unfold Core.G; rw [← e3]; ring
  have hTc : P.T b = (P.k b*R+R-gU)*P.h b := by unfold Core.T; rw [hau, hGc]; ring
  refine ⟨R, P.k b*R, gU, P.k b*R+R-gU, hR, ?_, ?_, e2.symm, ?_, ?_, by ring, ?_⟩
  · rw [hTc] at hTb; exact (pos_iff_pos_of_mul_pos hTb).2 hh
  · have h1 : P.te*(R*P.h b) = b*P.tI b := by rw [e3, r]; field_simp
    have h2 : P.te*(R*P.h b) = P.te*(1-P.f b)*R-b*P.rI*R := by unfold h; field_simp
    linarith
  · have h0 : P.a b = P.m*gU*P.h b := by
      have : P.a b = P.m*(P.a b/P.m) := by field_simp
      rw [this, hau]; ring
    have h1 : (R*(1-P.n*P.k b)-P.ep-P.m*gU)*P.h b = 0 := by
      have : (R*(1-P.n*P.k b)-P.ep-P.m*gU)*P.h b = P.a b-P.m*gU*P.h b := by unfold a; rw [← e3]; ring
      rw [this, h0]; ring
    have := (mul_eq_zero.1 h1).resolve_right hh.ne'
    linarith
  · have := mul_pos hR (k_gt hh); linarith
  · have eK : P.te*P.g b/b*(P.k b*R+R)*P.h b = P.g b*P.tI b*(1+P.k b) := by
      have : P.te*P.g b/b*(P.k b*R+R)*P.h b = P.te*P.g b/b*(R*P.h b)*(1+P.k b) := by ring
      rw [this, e3, r]; field_simp
    have h1 : P.H b = P.h b^2*(gU*(P.tU b+P.rU*(P.k b*R+R-gU))
        -(P.k b*R+R-gU)*(P.tU b-P.te*P.g b/b*(P.k b*R+R))) := by
      unfold H; rw [hau, hTc, ← eK]; ring
    rw [hH] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero 2 hh.ne')
    linarith
end Core

/-! ## The model -/
open MeasureTheory ProbabilityTheory

/-- Kyle (1989) with noise demand `z - ep * p`. `N` informed and `M` uninformed speculators;
risk aversions `rI`, `rU` (zero means risk neutral); `v ~ N(0, 1/tv)`; signals `i_n = v + e_n`,
`e_n ~ N(0, 1/te)`; `z ~ N(zb, s2)`; all independent. -/
structure Model where
  N : ℕ
  M : ℕ
  rI : ℝ
  rU : ℝ
  tv : ℝ
  te : ℝ
  s2 : ℝ
  zb : ℝ
  ep : ℝ
  hrI : 0 ≤ rI
  hrU : 0 ≤ rU
  htv : 0 < tv
  hte : 0 < te
  hs2 : 0 < s2
  hep : 0 < ep

/-- Expected utility of buying `x` along the supply line `price = P + l * x`, when the value has
the normal law with mean `mean` and precision `t`: expected profit if `ρ = 0`, exponential
utility `-exp (-ρ * profit)` otherwise. -/
noncomputable def EU (ρ mean t P l x : ℝ) : ℝ :=
  if ρ = 0 then ∫ v, (v-(P+l*x))*x ∂(gaussianReal mean (Real.toNNReal (1/t)))
  else ∫ v, -Real.exp (-ρ*((v-(P+l*x))*x)) ∂(gaussianReal mean (Real.toNNReal (1/t)))

/-- A symmetric linear profile: `X_n(p, i) = muI + b * i - gI * p`, `Y_m(p) = muU - gU * p`. -/
@[ext] structure Profile where
  b : ℝ
  gI : ℝ
  muI : ℝ
  gU : ℝ
  muU : ℝ

namespace Model
variable (A : Model) (S : Profile)

/-- Slope of total demand; the market clears at `(b * sum of signals + z + N muI + M muU)/slope`. -/
noncomputable def slope : ℝ := A.N*S.gI+A.M*S.gU+A.ep
/-- the price when `w = b * (the signals the trader does not see as his own) + z` and the trader's
own signal adds `y` to demand -/
noncomputable def price (y w : ℝ) : ℝ := (w+y+A.N*S.muI+A.M*S.muU)/A.slope S

/-- weight of `w` about `v` for one who sees `w = b * (sum of k signals) + z`:
`w - zb = k b v + noise`, the noise having variance `k b^2/te + s2` -/
noncomputable def wt (k : ℝ) : ℝ := k*S.b/(k*S.b^2/A.te+A.s2)
/-- precision of `v` given the own signal and `w` made of the `N - 1` other signals -/
noncomputable def precI : ℝ := A.tv+A.te+((A.N:ℝ)-1)*S.b*A.wt S ((A.N:ℝ)-1)
noncomputable def meanI (i w : ℝ) : ℝ := (A.te*i+A.wt S ((A.N:ℝ)-1)*(w-A.zb))/A.precI S
/-- precision of `v` given `w` made of all `N` signals -/
noncomputable def precU : ℝ := A.tv+A.N*S.b*A.wt S A.N
noncomputable def meanU (w : ℝ) : ℝ := A.wt S A.N*(w-A.zb)/A.precU S

/-- slope of the supply that faces one informed speculator, as quantity per unit of price -/
noncomputable def R : ℝ := A.slope S-S.gI
noncomputable def T : ℝ := A.slope S-S.gU

/-- **Symmetric linear equilibrium** (Kyle 1989, Section 5). The market clears and every trader
faces a supply line of finite slope (Kyle's necessary conditions, pp. 329-330). In every state,
that is for each own signal and each position of the residual supply line, the quantity that the
schedule gives is at least as good as any other quantity on that line. Parameters of a group with
no members are set to zero. -/
def IsEquilibrium : Prop :=
  A.slope S ≠ 0 ∧
  (A.N = 0 → S.b = 0 ∧ S.gI = 0 ∧ S.muI = 0) ∧
  (A.M = 0 → S.gU = 0 ∧ S.muU = 0) ∧
  (1 ≤ A.N → A.R S ≠ 0 ∧ ∀ i w x : ℝ,
    EU A.rI (A.meanI S i w) (A.precI S) ((w+((A.N:ℝ)-1)*S.muI+A.M*S.muU)/A.R S) (1/A.R S) x ≤
    EU A.rI (A.meanI S i w) (A.precI S) ((w+((A.N:ℝ)-1)*S.muI+A.M*S.muU)/A.R S) (1/A.R S)
      (S.muI+S.b*i-S.gI*A.price S (S.b*i) w)) ∧
  (1 ≤ A.M → A.T S ≠ 0 ∧ ∀ w y : ℝ,
    EU A.rU (A.meanU S w) (A.precU S) ((w+A.N*S.muI+((A.M:ℝ)-1)*S.muU)/A.T S) (1/A.T S) y ≤
    EU A.rU (A.meanU S w) (A.precU S) ((w+A.N*S.muI+((A.M:ℝ)-1)*S.muU)/A.T S) (1/A.T S)
      (S.muU-S.gU*A.price S 0 w))
end Model

/-! ### Best replies -/

theorem EU_risk {ρ m t P l x : ℝ} (hρ : ρ ≠ 0) (ht : 0 < t) :
    EU ρ m t P l x = -Real.exp (-ρ*((m-P)*x-(l+ρ/(2*t))*x^2)) := by
  unfold EU; rw [ite_eq_right hρ, integral_neg]
  have h := congrFun (mgf_id_gaussianReal (μ := m) (v := Real.toNNReal (1/t))) (-ρ*x)
  simp only [mgf, id] at h
  have e : ∀ v : ℝ, Real.exp (-ρ*((v-(P+l*x))*x)) = Real.exp (ρ*(P+l*x)*x)*Real.exp (-ρ*x*v) := by
    intro v; rw [← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, h, ← Real.exp_add, Real.coe_toNNReal _ (by positivity)]
  congr 2; field_simp; ring

theorem EU_neutral {m t P l x : ℝ} : EU 0 m t P l x = (m-P)*x-l*x^2 := by
  unfold EU; rw [ite_eq_left rfl]
  have hi : Integrable (fun v : ℝ => v) (gaussianReal m (Real.toNNReal (1/t))) :=
    (memLp_id_gaussianReal (μ := m) (v := Real.toNNReal (1/t)) 1).integrable (by simp)
  rw [integral_mul_const, integral_sub hi (integrable_const _), integral_id_gaussianReal]
  simp; ring

theorem EU_le {ρ m t P l x y : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t) :
    EU ρ m t P l x ≤ EU ρ m t P l y ↔
      (m-P)*x-(l+ρ/(2*t))*x^2 ≤ (m-P)*y-(l+ρ/(2*t))*y^2 := by
  rcases hρ.eq_or_lt with h | h
  · rw [← h, EU_neutral, EU_neutral]; simp
  · rw [EU_risk h.ne' ht, EU_risk h.ne' ht, neg_le_neg_iff, Real.exp_le_exp]
    constructor
    · intro h1
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_left hc h; linarith
    · intro h1; have := mul_le_mul_of_nonneg_left h1 h.le; linarith

theorem quad_max {B a x : ℝ} :
    (∀ y, B*y-a*y^2 ≤ B*x-a*x^2) ↔ 0 ≤ a ∧ 2*a*x = B := by
  constructor
  · intro h
    have k : ∀ t, (B-2*a*x)*t ≤ a*t^2 := by intro t; have := h (x+t); linarith
    have ha : 0 ≤ a := by have := k 1; have := k (-1); linarith
    refine ⟨ha, ?_⟩
    have h1 := k ((B-2*a*x)/(a+1))
    have hp : 0 < a+1 := by linarith
    have e1 : (B-2*a*x)*((B-2*a*x)/(a+1))*(a+1)^2 = (B-2*a*x)^2*(a+1) := by field_simp
    have e2 : a*((B-2*a*x)/(a+1))^2*(a+1)^2 = a*(B-2*a*x)^2 := by field_simp
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (a+1))
    rw [e1, e2] at h2
    have : (B-2*a*x)^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  · rintro ⟨ha, rfl⟩ y; nlinarith [mul_nonneg ha (sq_nonneg (y-x))]

/-- One trader in one state: his quantity `x` at the price `p` is best on the line exactly if the
second order condition holds and `(t/X + ρ) x = t (mean - p)`. -/
theorem best {ρ m t X P x p : ℝ} (hρ : 0 ≤ ρ) (ht : 0 < t) (hX : X ≠ 0) (hp : p = P+x/X) :
    (∀ y, EU ρ m t P (1/X) y ≤ EU ρ m t P (1/X) x) ↔
      0 ≤ 1/X+ρ/(2*t) ∧ (t/X+ρ)*x = t*m-t*p := by
  simp_rw [EU_le hρ ht]
  rw [quad_max]
  refine and_congr_right fun _ => ?_
  have ht' := ht.ne'
  rw [hp]
  have e : t*(2*(1/X+ρ/(2*t))*x-(m-P)) = (t/X+ρ)*x-(t*m-t*(P+x/X)) := by field_simp; ring
  constructor
  · intro h; have : t*(2*(1/X+ρ/(2*t))*x-(m-P)) = 0 := by rw [h]; ring
    linarith
  · intro h
    have : t*(2*(1/X+ρ/(2*t))*x-(m-P)) = 0 := by rw [e, h]; ring
    have := (mul_eq_zero.1 this).resolve_left ht'
    linarith

/-- Comparing coefficients over all states. -/
theorem coeffs {c β γ μ te κ zb t K G : ℝ} (hG : G ≠ 0) :
    (∀ i w : ℝ, c*(μ+β*i-γ*((w+K+β*i)/G)) = te*i+κ*(w-zb)-t*((w+K+β*i)/G)) ↔
      c*β = te-κ*β ∧ c*γ = t-κ*G ∧ c*μ = -κ*(K+zb) := by
  constructor
  · intro h
    have h1 := h 0 (-K)
    have h2 := h 1 (-K-β)
    have h3 := h 0 (G-K)
    have e1 : (-K+K+β*0)/G = 0 := by simp
    have e2 : (-K-β+K+β*1)/G = 0 := by ring_nf
    have e3 : (G-K+K+β*0)/G = 1 := by rw [show G-K+K+β*0 = G by ring]; exact div_self hG
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ i w
    have e : w = G*((w+K+β*i)/G)-K-β*i := by field_simp; ring
    set p := (w+K+β*i)/G
    rw [e]
    linear_combination h3+i*h1-p*h2

namespace Model
variable {A : Model} {S : Profile}

theorem precI_pos (hN : 1 ≤ A.N) : 0 < A.precI S := by
  have h1 : (0:ℝ) ≤ (A.N:ℝ)-1 := by have : (1:ℝ) ≤ A.N := by exact_mod_cast hN
                                    linarith
  have := A.htv; have := A.hte; have := A.hs2
  have : 0 ≤ ((A.N:ℝ)-1)*S.b*A.wt S ((A.N:ℝ)-1) := by
    have e : ((A.N:ℝ)-1)*S.b*A.wt S ((A.N:ℝ)-1)
        = (((A.N:ℝ)-1)*S.b)^2/(((A.N:ℝ)-1)*S.b^2/A.te+A.s2) := by unfold wt; ring
    rw [e]; positivity
  unfold precI; linarith
theorem precU_pos : 0 < A.precU S := by
  have := A.htv; have := A.hte; have := A.hs2
  have : 0 ≤ A.N*S.b*A.wt S A.N := by
    have e : A.N*S.b*A.wt S A.N = (A.N*S.b)^2/(A.N*S.b^2/A.te+A.s2) := by unfold wt; ring
    rw [e]; positivity
  unfold precU; linarith

/-- The informed speculators' part of the definition, as equations. -/
theorem informed_iff (hN : 1 ≤ A.N) (hG : A.slope S ≠ 0) (hR : A.R S ≠ 0) :
    (∀ i w x : ℝ,
    EU A.rI (A.meanI S i w) (A.precI S) ((w+((A.N:ℝ)-1)*S.muI+A.M*S.muU)/A.R S) (1/A.R S) x ≤
    EU A.rI (A.meanI S i w) (A.precI S) ((w+((A.N:ℝ)-1)*S.muI+A.M*S.muU)/A.R S) (1/A.R S)
      (S.muI+S.b*i-S.gI*A.price S (S.b*i) w)) ↔
    0 ≤ 1/A.R S+A.rI/(2*A.precI S) ∧
    (A.precI S/A.R S+A.rI)*S.b = A.te-A.wt S ((A.N:ℝ)-1)*S.b ∧
    (A.precI S/A.R S+A.rI)*S.gI = A.precI S-A.wt S ((A.N:ℝ)-1)*A.slope S ∧
    (A.precI S/A.R S+A.rI)*S.muI = -A.wt S ((A.N:ℝ)-1)*(A.N*S.muI+A.M*S.muU+A.zb) := by
  have ht := precI_pos (S := S) hN
  have key : ∀ i w : ℝ, A.price S (S.b*i) w = (w+((A.N:ℝ)-1)*S.muI+A.M*S.muU)/A.R S
      +(S.muI+S.b*i-S.gI*A.price S (S.b*i) w)/A.R S := by
    intro i w
    have h1 : A.price S (S.b*i) w*A.slope S = w+S.b*i+A.N*S.muI+A.M*S.muU := by
      unfold price; exact div_mul_cancel₀ _ hG
    rw [← add_div, eq_div_iff hR]
    have : A.R S = A.slope S-S.gI := rfl
    rw [this]; linarith
  have h0 : ∀ i w : ℝ, _ := fun i w => best (ρ := A.rI) (m := A.meanI S i w) A.hrI ht hR (key i w)
  simp_rw [h0]
  have hm : ∀ i w, A.precI S*A.meanI S i w = A.te*i+A.wt S ((A.N:ℝ)-1)*(w-A.zb) := by
    intro i w; unfold meanI; field_simp
  have hp : ∀ i w, A.price S (S.b*i) w = (w+(A.N*S.muI+A.M*S.muU)+S.b*i)/A.slope S := by
    intro i w; unfold price; congr 1; ring
  rw [← coeffs (te := A.te) (β := S.b) (t := A.precI S) (zb := A.zb) hG]
  constructor
  · intro h; refine ⟨(h 0 0).1, fun i w => ?_⟩
    have := (h i w).2; rw [hm, hp] at this; exact this
  · rintro ⟨h1, h2⟩ i w; refine ⟨h1, ?_⟩; rw [hm, hp]; exact h2 i w

/-- The uninformed speculators' part of the definition, as equations. -/
theorem uninformed_iff (hG : A.slope S ≠ 0) (hT : A.T S ≠ 0) :
    (∀ w y : ℝ,
    EU A.rU (A.meanU S w) (A.precU S) ((w+A.N*S.muI+((A.M:ℝ)-1)*S.muU)/A.T S) (1/A.T S) y ≤
    EU A.rU (A.meanU S w) (A.precU S) ((w+A.N*S.muI+((A.M:ℝ)-1)*S.muU)/A.T S) (1/A.T S)
      (S.muU-S.gU*A.price S 0 w)) ↔
    0 ≤ 1/A.T S+A.rU/(2*A.precU S) ∧
    (A.precU S/A.T S+A.rU)*S.gU = A.precU S-A.wt S A.N*A.slope S ∧
    (A.precU S/A.T S+A.rU)*S.muU = -A.wt S A.N*(A.N*S.muI+A.M*S.muU+A.zb) := by
  have ht := precU_pos (A := A) (S := S)
  have key : ∀ w : ℝ, A.price S 0 w = (w+A.N*S.muI+((A.M:ℝ)-1)*S.muU)/A.T S
      +(S.muU-S.gU*A.price S 0 w)/A.T S := by
    intro w
    have h1 : A.price S 0 w*A.slope S = w+0+A.N*S.muI+A.M*S.muU := by
      unfold price; exact div_mul_cancel₀ _ hG
    rw [← add_div, eq_div_iff hT]
    have : A.T S = A.slope S-S.gU := rfl
    rw [this]; linarith
  have h0 : ∀ w : ℝ, _ := fun w => best (ρ := A.rU) (m := A.meanU S w) A.hrU ht hT (key w)
  simp_rw [h0]
  have hm : ∀ w, A.precU S*A.meanU S w = A.wt S A.N*(w-A.zb) := by
    intro w; unfold meanU; field_simp
  have hp : ∀ w, A.price S 0 w = (w+(A.N*S.muI+A.M*S.muU)+0*(0:ℝ))/A.slope S := by
    intro w; unfold price; congr 1; ring
  have hc := coeffs (c := A.precU S/A.T S+A.rU) (β := 0) (γ := S.gU) (μ := S.muU) (te := 0)
    (κ := A.wt S A.N) (zb := A.zb) (t := A.precU S) (K := A.N*S.muI+A.M*S.muU) hG
  constructor
  · intro h
    have h2 := hc.1 (fun i w => by
      have := (h w).2; rw [hm, hp] at this
      simp only [zero_mul, add_zero, zero_add] at this ⊢; exact this)
    exact ⟨(h 0).1, h2.2.1, h2.2.2⟩
  · rintro ⟨h1, h2, h3⟩ w
    refine ⟨h1, ?_⟩
    have := hc.2 ⟨by ring, h2, h3⟩ 0 w
    rw [hm, hp]
    simp only [zero_mul, add_zero, zero_add] at this ⊢; exact this

/-! ### Slopes and constants -/

/-- The conditions on the slopes `b`, `gI`, `gU`; the constants do not enter. -/
def SlopeSys (A : Model) (S : Profile) : Prop :=
  A.slope S ≠ 0 ∧ (A.N = 0 → S.b = 0 ∧ S.gI = 0) ∧ (A.M = 0 → S.gU = 0) ∧
  (1 ≤ A.N → A.R S ≠ 0 ∧ 0 ≤ 1/A.R S+A.rI/(2*A.precI S) ∧
    (A.precI S/A.R S+A.rI)*S.b = A.te-A.wt S ((A.N:ℝ)-1)*S.b ∧
    (A.precI S/A.R S+A.rI)*S.gI = A.precI S-A.wt S ((A.N:ℝ)-1)*A.slope S) ∧
  (1 ≤ A.M → A.T S ≠ 0 ∧ 0 ≤ 1/A.T S+A.rU/(2*A.precU S) ∧
    (A.precU S/A.T S+A.rU)*S.gU = A.precU S-A.wt S A.N*A.slope S)

def ConstSys (A : Model) (S : Profile) : Prop :=
  (A.N = 0 → S.muI = 0) ∧ (A.M = 0 → S.muU = 0) ∧
  (1 ≤ A.N → (A.precI S/A.R S+A.rI)*S.muI
    = -A.wt S ((A.N:ℝ)-1)*(A.N*S.muI+A.M*S.muU+A.zb)) ∧
  (1 ≤ A.M → (A.precU S/A.T S+A.rU)*S.muU = -A.wt S A.N*(A.N*S.muI+A.M*S.muU+A.zb))

theorem isEquilibrium_iff : A.IsEquilibrium S ↔ A.SlopeSys S ∧ A.ConstSys S := by
  constructor
  · rintro ⟨hG, h1, h2, h3, h4⟩
    refine ⟨⟨hG, fun h => ⟨(h1 h).1, (h1 h).2.1⟩, fun h => (h2 h).1, fun h => ?_, fun h => ?_⟩,
      fun h => (h1 h).2.2, fun h => (h2 h).2, fun h => ?_, fun h => ?_⟩
    · obtain ⟨hR, h5⟩ := h3 h
      obtain ⟨a, b, c, -⟩ := (informed_iff h hG hR).1 h5
      exact ⟨hR, a, b, c⟩
    · obtain ⟨hT, h5⟩ := h4 h
      obtain ⟨a, b, -⟩ := (uninformed_iff hG hT).1 h5
      exact ⟨hT, a, b⟩
    · obtain ⟨hR, h5⟩ := h3 h
      exact ((informed_iff h hG hR).1 h5).2.2.2
    · obtain ⟨hT, h5⟩ := h4 h
      exact ((uninformed_iff hG hT).1 h5).2.2
  · rintro ⟨⟨hG, h1, h2, h3, h4⟩, k1, k2, k3, k4⟩
    refine ⟨hG, fun h => ⟨(h1 h).1, (h1 h).2, k1 h⟩, fun h => ⟨h2 h, k2 h⟩, fun h => ?_, fun h => ?_⟩
    · obtain ⟨hR, a, b, c⟩ := h3 h
      exact ⟨hR, (informed_iff h hG hR).2 ⟨a, b, c, k3 h⟩⟩
    · obtain ⟨hT, a, b⟩ := h4 h
      exact ⟨hT, (uninformed_iff hG hT).2 ⟨a, b, k4 h⟩⟩

/-- The core that belongs to a model with at least one informed speculator. -/
noncomputable def core (A : Model) (hN : 1 ≤ A.N) : Core where
  n := (A.N:ℝ)-1
  m := A.M
  rI := A.rI
  rU := A.rU
  tv := A.tv
  te := A.te
  sz := A.s2*A.te
  ep := A.ep
  hn := by have : (1:ℝ) ≤ A.N := by exact_mod_cast hN
           linarith
  hrI := A.hrI
  hrU := A.hrU
  htv := A.htv
  hte := A.hte
  hsz := mul_pos A.hs2 A.hte
  hep := A.hep

theorem wt_f (hN : 1 ≤ A.N) : A.wt S ((A.N:ℝ)-1)*S.b = A.te*(A.core hN).f S.b := by
  have h := (Core.dI (P := A.core hN) S.b).ne'
  have hte := A.hte.ne'
  simp only [core] at h
  unfold wt Core.f; simp only [core]
  have e : ((A.N:ℝ)-1)*S.b^2/A.te+A.s2 = (((A.N:ℝ)-1)*S.b^2+A.s2*A.te)/A.te := by field_simp
  rw [e]; field_simp
theorem wt_g (hN : 1 ≤ A.N) : A.wt S A.N*S.b = A.te*(A.core hN).g S.b := by
  have h := (Core.dU (P := A.core hN) S.b).ne'
  have hte := A.hte.ne'
  simp only [core, sub_add_cancel] at h
  unfold wt Core.g; simp only [core, sub_add_cancel]
  have e : (A.N:ℝ)*S.b^2/A.te+A.s2 = ((A.N:ℝ)*S.b^2+A.s2*A.te)/A.te := by field_simp
  rw [e]; field_simp
theorem precI_core (hN : 1 ≤ A.N) : A.precI S = (A.core hN).tI S.b := by
  have := wt_f (S := S) hN
  have e : (A.core hN).tI S.b = A.tv+A.te+((A.N:ℝ)-1)*A.te*(A.core hN).f S.b := rfl
  rw [e]; unfold precI; linear_combination ((A.N:ℝ)-1)*this
theorem precU_core (hN : 1 ≤ A.N) : A.precU S = (A.core hN).tU S.b := by
  have := wt_g (S := S) hN
  have e : (A.core hN).tU S.b = A.tv+((A.N:ℝ)-1+1)*A.te*(A.core hN).g S.b := rfl
  rw [e]; unfold precU; linear_combination (A.N:ℝ)*this

theorem div_form {t X ρ y z : ℝ} (hX : X ≠ 0) : (t/X+ρ)*y = z ↔ y*(t+ρ*X) = X*z := by
  have e : X*((t/X+ρ)*y) = y*(t+ρ*X) := by field_simp
  rw [← e]
  exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hX h⟩

/-- The informed speculators' slope conditions in the letters of the core. -/
theorem informed_core (hN : 1 ≤ A.N) (hR : A.R S ≠ 0) (hb : S.b ≠ 0) :
    ((A.precI S/A.R S+A.rI)*S.b = A.te-A.wt S ((A.N:ℝ)-1)*S.b ∧
    (A.precI S/A.R S+A.rI)*S.gI = A.precI S-A.wt S ((A.N:ℝ)-1)*A.slope S) ↔
    (S.b*((A.core hN).tI S.b+A.rI*A.R S) = A.te*(1-(A.core hN).f S.b)*A.R S ∧
      S.gI = S.b*(A.core hN).tI S.b/A.te-(A.core hN).f S.b*A.R S) := by
  have h1 := wt_f (S := S) hN
  have hs : A.slope S = S.gI+A.R S := by unfold R; ring
  have hte := A.hte.ne'
  rw [precI_core hN]
  have e1 : (A.core hN).tI S.b/A.R S+A.rI = (A.core hN).tI S.b/A.R S+A.rI := rfl
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨?_, ?_⟩
    · have := (div_form hR).1 h2; rw [this, h1]; ring
    · have h4 : A.te*S.gI = S.b*(A.core hN).tI S.b-A.te*(A.core hN).f S.b*A.R S := by
        rw [hs] at h3
        linear_combination S.b*h3-S.gI*h2-(A.R S)*h1
      field_simp; linarith
  · rintro ⟨h2, h3⟩
    have h2' : ((A.core hN).tI S.b/A.R S+A.rI)*S.b = A.te-A.wt S ((A.N:ℝ)-1)*S.b := by
      rw [div_form hR, h1, h2]; ring
    refine ⟨h2', ?_⟩
    have h4 : A.te*S.gI = S.b*(A.core hN).tI S.b-A.te*(A.core hN).f S.b*A.R S := by
      rw [h3]; field_simp
    refine mul_left_cancel₀ hb ?_
    rw [hs]
    linear_combination S.gI*h2'+h4+(A.R S)*h1

theorem uninformed_core (hN : 1 ≤ A.N) (hT : A.T S ≠ 0) (hb : S.b ≠ 0) :
    ((A.precU S/A.T S+A.rU)*S.gU = A.precU S-A.wt S A.N*A.slope S) ↔
    S.gU*((A.core hN).tU S.b+A.rU*A.T S)
      = A.T S*((A.core hN).tU S.b-A.te*(A.core hN).g S.b/S.b*A.slope S) := by
  have h1 : A.wt S A.N = A.te*(A.core hN).g S.b/S.b := by
    rw [← wt_g (S := S) hN]; field_simp
  rw [div_form hT, precU_core hN, h1]

theorem b_ne (hN : 1 ≤ A.N) (h : A.SlopeSys S) : S.b ≠ 0 := by
  intro hb
  have := (h.2.2.2.1 hN).2.2.1
  rw [hb] at this
  have := A.hte; linarith

/-- With informed and uninformed speculators the slopes are those of the core solution. -/
theorem slopes_NM (hN : 1 ≤ A.N) (hM : 1 ≤ A.M) (h : A.SlopeSys S) :
    0 < A.R S ∧ 0 < A.T S ∧ (A.core hN).Sol S.b ∧
      S.gI = (A.core hN).k S.b*((A.core hN).r S.b/(A.core hN).h S.b) ∧
      S.gU = (A.core hN).a S.b/(A.M*(A.core hN).h S.b) := by
  have hb := b_ne hN h
  obtain ⟨hG, -, -, h3, h4⟩ := h
  obtain ⟨hR, s1, e1, e2⟩ := h3 hN
  obtain ⟨hT, s2, e3⟩ := h4 hM
  obtain ⟨c1, c2⟩ := (informed_core hN hR hb).1 ⟨e1, e2⟩
  have c3 := (uninformed_core hN hT hb).1 e3
  rw [precI_core hN] at s1
  rw [precU_core hN] at s2
  have hm : (1:ℝ) ≤ (A.core hN).m := by
    show (1:ℝ) ≤ A.M
    exact_mod_cast hM
  refine Core.to_core (P := A.core hN) hm (G := A.slope S) hR s1 c1 c2 ?_ ?_ hG ?_ hT s2 c3
  · unfold R; ring
  · show A.slope S = ((A.N:ℝ)-1+1)*S.gI+A.M*S.gU+A.ep
    unfold slope; ring
  · unfold T; ring

theorem slopes_N0 (hN : 1 ≤ A.N) (hM : A.M = 0) (h : A.SlopeSys S) :
    0 < A.R S ∧ (A.core hN).Sol0 S.b ∧
      S.gI = (A.core hN).k S.b*((A.core hN).r S.b/(A.core hN).h S.b) := by
  have hb := b_ne hN h
  obtain ⟨hG, -, -, h3, -⟩ := h
  obtain ⟨hR, s1, e1, e2⟩ := h3 hN
  obtain ⟨c1, c2⟩ := (informed_core hN hR hb).1 ⟨e1, e2⟩
  rw [precI_core hN] at s1
  refine Core.to_core0 (P := A.core hN) (G := A.slope S) hR s1 c1 c2 ?_ ?_
  · unfold R; ring
  · show A.slope S = ((A.N:ℝ)-1+1)*S.gI+A.ep
    unfold slope; rw [hM]; push_cast; ring

/-- Without informed speculators. -/
theorem slopes_0M (hN : A.N = 0) (hM : 1 ≤ A.M) (h : A.SlopeSys S) :
    0 < A.T S ∧ A.T S = ((A.M:ℝ)-1)*S.gU+A.ep ∧ S.gU*(A.tv+A.rU*A.T S) = A.tv*A.T S := by
  obtain ⟨hG, h1, -, -, h4⟩ := h
  obtain ⟨hb, hg⟩ := h1 hN
  obtain ⟨hT, s2, e3⟩ := h4 hM
  have hp : A.precU S = A.tv := by unfold precU; rw [hN]; simp
  have hw : A.wt S A.N = 0 := by unfold wt; rw [hN]; simp
  have hTe : A.T S = ((A.M:ℝ)-1)*S.gU+A.ep := by unfold T slope; rw [hN, hg]; push_cast; ring
  rw [hp, hw, div_form hT] at e3
  rw [hp] at s2
  have e4 : S.gU*(A.tv+A.rU*A.T S) = A.tv*A.T S := by rw [e3]; ring
  refine ⟨?_, hTe, e4⟩
  have htv := A.htv
  have hm : (0:ℝ) ≤ (A.M:ℝ)-1 := by have : (1:ℝ) ≤ A.M := by exact_mod_cast hM
                                    linarith
  rcases lt_or_gt_of_ne hT with h | h
  · exfalso
    have h5 := Core.soc_neg htv h s2
    have h6 : 0 < S.gU := by
      by_contra hc; push Not at hc
      have := mul_nonneg_of_nonpos_of_nonpos hc (by linarith : A.tv+A.rU*A.T S ≤ 0)
      have := mul_neg_of_pos_of_neg htv h
      linarith
    have := mul_nonneg hm h6.le; have := A.hep; linarith
  · exact h

theorem slopes_unique {S S' : Profile} (h : A.SlopeSys S) (h' : A.SlopeSys S') :
    S.b = S'.b ∧ S.gI = S'.gI ∧ S.gU = S'.gU := by
  rcases Nat.eq_zero_or_pos A.N with hN | hN
  · obtain ⟨b0, g0⟩ := h.2.1 hN
    obtain ⟨b0', g0'⟩ := h'.2.1 hN
    refine ⟨by rw [b0, b0'], by rw [g0, g0'], ?_⟩
    rcases Nat.eq_zero_or_pos A.M with hM | hM
    · rw [h.2.2.1 hM, h'.2.2.1 hM]
    · obtain ⟨t0, t1, t2⟩ := slopes_0M hN hM h
      obtain ⟨t0', t1', t2'⟩ := slopes_0M hN hM h'
      have hr := A.hrU; have htv := A.htv; have hep := A.hep
      have q : ∀ t g : ℝ, t = ((A.M:ℝ)-1)*g+A.ep → g*(A.tv+A.rU*t) = A.tv*t →
          (t-A.ep)*(A.tv+A.rU*t) = ((A.M:ℝ)-1)*A.tv*t := by
        intro t g h1 h2
        have : t-A.ep = ((A.M:ℝ)-1)*g := by linarith
        rw [this]; linear_combination ((A.M:ℝ)-1)*h2
      have q1 := q _ _ t1 t2
      have q2 := q _ _ t1' t2'
      have e : (A.T S-A.T S')*(A.tv*A.ep+A.rU*A.T S*A.T S') = 0 := by
        linear_combination A.T S'*q1-A.T S*q2
      have hp : 0 < A.tv*A.ep+A.rU*A.T S*A.T S' := by positivity
      have hTT : A.T S = A.T S' := by
        have := (mul_eq_zero.1 e).resolve_right hp.ne'; linarith
      have hd : 0 < A.tv+A.rU*A.T S := by positivity
      refine mul_right_cancel₀ hd.ne' ?_
      rw [t2, hTT, t2']
  · rcases Nat.eq_zero_or_pos A.M with hM | hM
    · obtain ⟨-, s, g⟩ := slopes_N0 hN hM h
      obtain ⟨-, s', g'⟩ := slopes_N0 hN hM h'
      have hb := Core.sol0_unique s s'
      exact ⟨hb, by rw [g, g', hb], by rw [h.2.2.1 hM, h'.2.2.1 hM]⟩
    · obtain ⟨-, -, s, g, u⟩ := slopes_NM hN hM h
      obtain ⟨-, -, s', g', u'⟩ := slopes_NM hN hM h'
      have hm : (1:ℝ) ≤ (A.core hN).m := by
        show (1:ℝ) ≤ A.M
        exact_mod_cast hM
      have hb := Core.sol_unique hm s s'
      exact ⟨hb, by rw [g, g', hb], by rw [u, u', hb]⟩

/-- Weights in the constants: nonnegative numbers that depend on the slopes alone. -/
noncomputable def aI (A : Model) (S : Profile) : ℝ :=
  if A.N = 0 then 0 else A.wt S ((A.N:ℝ)-1)/(A.precI S/A.R S+A.rI)
noncomputable def aU (A : Model) (S : Profile) : ℝ :=
  if A.M = 0 then 0 else A.wt S A.N/(A.precU S/A.T S+A.rU)

theorem slopes_pos (h : A.SlopeSys S) :
    (1 ≤ A.N → 0 < A.R S ∧ 0 < S.b) ∧ (1 ≤ A.M → 0 < A.T S) ∧ 0 ≤ S.b := by
  rcases Nat.eq_zero_or_pos A.N with hN | hN
  · refine ⟨fun h1 => by omega, fun hM => (slopes_0M hN hM h).1, (h.2.1 hN).1.ge⟩
  · rcases Nat.eq_zero_or_pos A.M with hM | hM
    · obtain ⟨r, s, -⟩ := slopes_N0 hN hM h
      exact ⟨fun _ => ⟨r, s.1⟩, fun h1 => by omega, s.1.le⟩
    · obtain ⟨r, t, s, -⟩ := slopes_NM hN hM h
      exact ⟨fun _ => ⟨r, s.1⟩, fun _ => t, s.1.le⟩

theorem wt_nonneg {k : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ S.b) : 0 ≤ A.wt S k := by
  have := A.hte; have := A.hs2; unfold wt; positivity

theorem const_iff (h : A.SlopeSys S) : 0 ≤ A.aI S ∧ 0 ≤ A.aU S ∧
    (A.ConstSys S ↔ S.muI = -A.aI S*(A.N*S.muI+A.M*S.muU+A.zb) ∧
      S.muU = -A.aU S*(A.N*S.muI+A.M*S.muU+A.zb)) := by
  obtain ⟨p1, p2, hb⟩ := slopes_pos h
  have cI : 1 ≤ A.N → 0 < A.precI S/A.R S+A.rI := fun hN => by
    have := div_pos (precI_pos (S := S) hN) (p1 hN).1; have := A.hrI; linarith
  have cU : 1 ≤ A.M → 0 < A.precU S/A.T S+A.rU := fun hM => by
    have := div_pos (precU_pos (A := A) (S := S)) (p2 hM); have := A.hrU; linarith
  have wU : 0 ≤ A.wt S A.N := wt_nonneg (Nat.cast_nonneg _) hb
  have wI : 1 ≤ A.N → 0 ≤ A.wt S ((A.N:ℝ)-1) := fun hN => by
    refine wt_nonneg ?_ hb
    have : (1:ℝ) ≤ A.N := by exact_mod_cast hN
    linarith
  have d : ∀ c w x K : ℝ, 0 < c → (c*x = -w*K ↔ x = -(w/c)*K) := by
    intro c w x K hc
    rw [show -(w/c)*K = (-w*K)/c by ring, eq_div_iff hc.ne', mul_comm]
  have eI : (A.N = 0 → S.muI = 0) ∧ (1 ≤ A.N → (A.precI S/A.R S+A.rI)*S.muI
      = -A.wt S ((A.N:ℝ)-1)*(A.N*S.muI+A.M*S.muU+A.zb)) ↔
      S.muI = -A.aI S*(A.N*S.muI+A.M*S.muU+A.zb) := by
    unfold aI
    by_cases hN : A.N = 0
    · rw [ite_eq_left hN]
      exact ⟨fun h => by rw [h.1 hN]; ring, fun h => ⟨fun _ => by rw [h]; ring, fun h1 => by omega⟩⟩
    · have h1 : 1 ≤ A.N := by omega
      rw [ite_eq_right hN, ← d _ _ _ _ (cI h1)]
      exact ⟨fun h => h.2 h1, fun h => ⟨fun h2 => absurd h2 hN, fun _ => h⟩⟩
  have eU : (A.M = 0 → S.muU = 0) ∧ (1 ≤ A.M → (A.precU S/A.T S+A.rU)*S.muU
      = -A.wt S A.N*(A.N*S.muI+A.M*S.muU+A.zb)) ↔
      S.muU = -A.aU S*(A.N*S.muI+A.M*S.muU+A.zb) := by
    unfold aU
    by_cases hM : A.M = 0
    · rw [ite_eq_left hM]
      exact ⟨fun h => by rw [h.1 hM]; ring, fun h => ⟨fun _ => by rw [h]; ring, fun h1 => by omega⟩⟩
    · have h1 : 1 ≤ A.M := by omega
      rw [ite_eq_right hM, ← d _ _ _ _ (cU h1)]
      exact ⟨fun h => h.2 h1, fun h => ⟨fun h2 => absurd h2 hM, fun _ => h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold aI; split_ifs with hN
    · exact le_rfl
    · exact div_nonneg (wI (by omega)) (cI (by omega)).le
  · unfold aU; split_ifs with hM
    · exact le_rfl
    · exact div_nonneg wU (cU (by omega)).le
  · rw [← eI, ← eU]; unfold ConstSys
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩, fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨a, b, c, d⟩⟩

theorem slopes_exist (hA : A.N = 0 → 2 ≤ A.M → 0 < A.rU) :
    ∃ b gI gU : ℝ, ∀ mu nu : ℝ, A.SlopeSys ⟨b, gI, mu, gU, nu⟩ := by
  have soc : ∀ X ρ t : ℝ, 0 < X → 0 ≤ ρ → 0 < t → 0 ≤ 1/X+ρ/(2*t) := by
    intro X ρ t h1 h2 h3; positivity
  rcases Nat.eq_zero_or_pos A.N with hN | hN
  · rcases Nat.eq_zero_or_pos A.M with hM | hM
    · refine ⟨0, 0, 0, fun mu nu => ⟨?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun h => by omega,
        fun h => by omega⟩⟩
      have := A.hep.ne'
      unfold slope; simpa using this
    · have hr := A.hrU; have htv := A.htv; have hep := A.hep
      have hm : (0:ℝ) ≤ (A.M:ℝ)-1 := by have : (1:ℝ) ≤ A.M := by exact_mod_cast hM
                                        linarith
      set φ : ℝ → ℝ := fun t => (t-A.ep)*(A.tv+A.rU*t)-((A.M:ℝ)-1)*A.tv*t with hφ
      have hc : Continuous φ := by fun_prop
      have hd : 0 ≤ ((A.M:ℝ)-1)*A.tv/A.rU := div_nonneg (mul_nonneg hm htv.le) hr
      set t1 := A.ep+((A.M:ℝ)-1)*A.tv/A.rU with ht1
      have ht1p : 0 < t1 := by linarith
      have h1 : 0 ≤ φ t1 := by
        have e : t1-A.ep = ((A.M:ℝ)-1)*A.tv/A.rU := by rw [ht1]; ring
        have e2 : ((A.M:ℝ)-1)*A.tv/A.rU*A.rU = ((A.M:ℝ)-1)*A.tv := by
          rcases hr.eq_or_lt with h0 | h0
          · have : A.M = 1 := by
              by_contra hne
              have := hA hN (by omega); linarith
            rw [this]; simp
          · field_simp
        have e3 : φ t1 = ((A.M:ℝ)-1)*A.tv/A.rU*A.tv
            +(((A.M:ℝ)-1)*A.tv/A.rU*A.rU-((A.M:ℝ)-1)*A.tv)*t1 := by simp only [hφ]; rw [e]; ring
        rw [e3, e2]; have := mul_nonneg hd htv.le; linarith
      have h0 : φ 0 < 0 := by
        have : φ 0 = -(A.ep*A.tv) := by simp only [hφ]; ring
        rw [this]; have := mul_pos hep htv; linarith
      obtain ⟨t, htm, ht⟩ := intermediate_value_Icc ht1p.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h0.le, h1⟩)
      have ht0 : 0 < t := by
        rcases htm.1.eq_or_lt with h2 | h2
        · rw [← h2] at ht; linarith
        · exact h2
      have hq : 0 < A.tv+A.rU*t := by positivity
      set g := A.tv*t/(A.tv+A.rU*t) with hg
      have hgp : 0 < g := by positivity
      have hg1 : g*(A.tv+A.rU*t) = A.tv*t := div_mul_cancel₀ _ hq.ne'
      have hteq : t = ((A.M:ℝ)-1)*g+A.ep := by
        have : (t-A.ep-((A.M:ℝ)-1)*g)*(A.tv+A.rU*t) = 0 := by
          simp only [hφ] at ht; linear_combination ht-((A.M:ℝ)-1)*hg1
        have := (mul_eq_zero.1 this).resolve_right hq.ne'; linarith
      refine ⟨0, 0, g, fun mu nu => ?_⟩
      have hTe : A.T ⟨0, 0, mu, g, nu⟩ = t := by
        unfold T slope; simp only []; rw [hN]; push_cast; linarith
      have hsl : A.slope ⟨0, 0, mu, g, nu⟩ = t+g := by
        have : A.T ⟨0, 0, mu, g, nu⟩ = A.slope ⟨0, 0, mu, g, nu⟩-g := rfl
        linarith
      have hp : A.precU ⟨0, 0, mu, g, nu⟩ = A.tv := by unfold precU; simp
      have hw : A.wt ⟨0, 0, mu, g, nu⟩ A.N = 0 := by unfold wt; simp
      refine ⟨by rw [hsl]; positivity, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega,
        fun _ => ⟨by rw [hTe]; exact ht0.ne', ?_, ?_⟩⟩
      · rw [hTe, hp]; exact soc _ _ _ ht0 hr htv
      · rw [hTe, hp, hw, div_form ht0.ne']
        show g*(A.tv+A.rU*t) = _
        rw [hg1]; ring
  · rcases Nat.eq_zero_or_pos A.M with hM | hM
    · obtain ⟨b, hs⟩ := Core.sol0_exists (A.core hN)
      obtain ⟨r, gI, hr, e1, e2, e3, e4⟩ := Core.of_core0 hs
      refine ⟨b, gI, 0, fun mu nu => ?_⟩
      have hsl : A.slope ⟨b, gI, mu, 0, nu⟩ = gI+r := by
        have : gI+r = ((A.N:ℝ)-1+1)*gI+A.ep := e3
        unfold slope; simp only []; linarith
      have hRe : A.R ⟨b, gI, mu, 0, nu⟩ = r := by
        have : A.R ⟨b, gI, mu, 0, nu⟩ = A.slope ⟨b, gI, mu, 0, nu⟩-gI := rfl
        linarith
      have hRn : A.R ⟨b, gI, mu, 0, nu⟩ ≠ 0 := by rw [hRe]; exact hr.ne'
      refine ⟨by rw [hsl]; exact e4.ne', fun h => by omega, fun _ => rfl, fun _ => ⟨hRn, ?_, ?_⟩,
        fun h => by omega⟩
      · rw [hRe]; exact soc _ _ _ hr A.hrI (precI_pos hN)
      · refine (informed_core hN hRn hs.1.ne').2 ⟨?_, ?_⟩
        · rw [hRe]; exact e1
        · rw [hRe]; exact e2
    · have hm : (1:ℝ) ≤ (A.core hN).m := by
        show (1:ℝ) ≤ A.M
        exact_mod_cast hM
      obtain ⟨b, hs⟩ := Core.sol_exists (P := A.core hN) hm
      obtain ⟨r, gI, gU, t, hr, ht, e1, e2, e3, e4, e5, e6⟩ := Core.of_core hm hs
      refine ⟨b, gI, gU, fun mu nu => ?_⟩
      have hsl : A.slope ⟨b, gI, mu, gU, nu⟩ = gI+r := by
        have : gI+r = ((A.N:ℝ)-1+1)*gI+A.M*gU+A.ep := e3
        unfold slope; simp only []; linarith
      have hRe : A.R ⟨b, gI, mu, gU, nu⟩ = r := by
        have : A.R ⟨b, gI, mu, gU, nu⟩ = A.slope ⟨b, gI, mu, gU, nu⟩-gI := rfl
        linarith
      have hTe : A.T ⟨b, gI, mu, gU, nu⟩ = t := by
        have : A.T ⟨b, gI, mu, gU, nu⟩ = A.slope ⟨b, gI, mu, gU, nu⟩-gU := rfl
        linarith
      have hRn : A.R ⟨b, gI, mu, gU, nu⟩ ≠ 0 := by rw [hRe]; exact hr.ne'
      have hTn : A.T ⟨b, gI, mu, gU, nu⟩ ≠ 0 := by rw [hTe]; exact ht.ne'
      refine ⟨by rw [hsl]; exact e4.ne', fun h => by omega, fun h => by omega,
        fun _ => ⟨hRn, ?_, ?_⟩, fun _ => ⟨hTn, ?_, ?_⟩⟩
      · rw [hRe]; exact soc _ _ _ hr A.hrI (precI_pos hN)
      · refine (informed_core hN hRn hs.1.ne').2 ⟨?_, ?_⟩
        · rw [hRe]; exact e1
        · rw [hRe]; exact e2
      · rw [hTe]; exact soc _ _ _ ht A.hrU precU_pos
      · refine (uninformed_core hN hTn hs.1.ne').2 ?_
        rw [hTe, hsl]; exact e6
end Model

/-- **Kyle (1989), p. 329: with elastic noise demand `z - ep p` a unique symmetric linear
equilibrium exists.** For every `ep > 0`, small or not, and any numbers `N`, `M` of informed and
uninformed speculators. The one case left out is `N = 0`, `M ≥ 2` with risk neutral uninformed
speculators, where there is none (`no_equilibrium_excluded`). -/
theorem kyle_elastic_noise (A : Model) (hA : A.N = 0 → 2 ≤ A.M → 0 < A.rU) :
    ∃! S : Profile, A.IsEquilibrium S := by
  obtain ⟨b, gI, gU, h⟩ := Model.slopes_exist hA
  obtain ⟨p1, p2, -⟩ := Model.const_iff (h 0 0)
  have eI : ∀ mu nu, A.aI ⟨b, gI, mu, gU, nu⟩ = A.aI ⟨b, gI, 0, gU, 0⟩ := fun _ _ => rfl
  have eU : ∀ mu nu, A.aU ⟨b, gI, mu, gU, nu⟩ = A.aU ⟨b, gI, 0, gU, 0⟩ := fun _ _ => rfl
  set x := A.aI ⟨b, gI, 0, gU, 0⟩
  set y := A.aU ⟨b, gI, 0, gU, 0⟩
  have hd : 0 < 1+A.N*x+A.M*y := by positivity
  set K := A.zb/(1+A.N*x+A.M*y) with hK
  have hKe : A.N*(-x*K)+A.M*(-y*K)+A.zb = K := by
    have : K*(1+A.N*x+A.M*y) = A.zb := div_mul_cancel₀ _ hd.ne'
    linarith
  refine ⟨⟨b, gI, -x*K, gU, -y*K⟩, ?_, ?_⟩
  · refine Model.isEquilibrium_iff.2 ⟨h _ _, ((Model.const_iff (h _ _)).2.2).2 ⟨?_, ?_⟩⟩
    · rw [eI]; simp only []; rw [hKe]
    · rw [eU]; simp only []; rw [hKe]
  · intro S' h'
    obtain ⟨s, c⟩ := Model.isEquilibrium_iff.1 h'
    obtain ⟨h1, h2, h3⟩ := Model.slopes_unique s (h 0 0)
    obtain ⟨b', gI', mu, gU', nu⟩ := S'
    simp only [] at h1 h2 h3
    subst h1 h2 h3
    obtain ⟨c1, c2⟩ := ((Model.const_iff s).2.2).1 c
    rw [eI] at c1; rw [eU] at c2
    simp only [] at c1 c2
    set L := (A.N:ℝ)*mu+A.M*nu+A.zb with hL
    have hLK : L = K := by
      rw [hK, eq_div_iff hd.ne']
      linear_combination hL+(A.N:ℝ)*c1+(A.M:ℝ)*c2
    rw [hLK] at c1 c2
    rw [c1, c2]

/-- The case left out: without informed speculators, at least two risk neutral uninformed ones. -/
theorem no_equilibrium_excluded (A : Model) (hN : A.N = 0) (hM : 2 ≤ A.M) (hr : A.rU = 0) :
    ¬ ∃ S : Profile, A.IsEquilibrium S := by
  rintro ⟨S, h⟩
  obtain ⟨h0, h1, h2⟩ := Model.slopes_0M hN (by omega) (Model.isEquilibrium_iff.1 h).1
  rw [hr] at h2
  have h3 : S.gU = A.T S := by
    refine mul_right_cancel₀ A.htv.ne' ?_; linarith
  have h4 : (2:ℝ) ≤ A.M := by exact_mod_cast hM
  rw [h3] at h1
  have := mul_nonneg (by linarith : (0:ℝ) ≤ (A.M:ℝ)-2) h0.le
  have := A.hep; linarith

/-! ## The beliefs are the true conditional laws

`meanI`, `precI`, `meanU`, `precU` were written down as formulas. Here they are derived from the
random variables: the error `v - mean` is independent of what the trader observes and normal with
mean zero and variance `1/precision`. -/

theorem gauss_split {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Fintype ι]
    {X : ι → Ω → ℝ} {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (h : ∀ i, HasLaw (X i) (gaussianReal 0 (Real.toNNReal (s i))) Q) (hi : iIndepFun X Q)
    (r p q : ι → ℝ) (h1 : ∑ i, r i*p i*s i = 0) (h2 : ∑ i, r i*q i*s i = 0) :
    IndepFun (fun ω => ∑ i, r i*X i ω) (fun ω => (∑ i, p i*X i ω, ∑ i, q i*X i ω)) Q ∧
    HasLaw (fun ω => ∑ i, r i*X i ω) (gaussianReal 0 (Real.toNNReal (∑ i, r i^2*s i))) Q := by
  classical
  have hg : ∀ i, HasGaussianLaw (X i) Q := fun i => (h i).hasGaussianLaw
  have hj := hi.hasGaussianLaw hg
  have hP : IsProbabilityMeasure Q := hj.isProbabilityMeasure
  have hL : ∀ i, MemLp (X i) 2 Q := fun i => (hg i).memLp_two
  have hvar : ∀ i, Var[X i; Q] = s i := by
    intro i; rw [(h i).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (hs i)]
  have hmean : ∀ i, ∫ ω, X i ω ∂Q = 0 := by
    intro i; rw [(h i).integral_eq, integral_id_gaussianReal]
  have hcov : ∀ a c : ι → ℝ, cov[fun ω => ∑ i, a i*X i ω, fun ω => ∑ i, c i*X i ω; Q]
      = ∑ i, a i*c i*s i := by
    intro a c
    rw [covariance_fun_sum_fun_sum (fun i => (hL i).const_mul _) (fun i => (hL i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (hL i).aestronglyMeasurable.aemeasurable, hvar]; ring
    · intro j _ hji
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (hi.indepFun hji.symm).covariance_eq_zero (hL i) (hL j)]; ring
    · intro hn; exact absurd (Finset.mem_univ i) hn
  let ev : ι → ((ι → ℝ) →L[ℝ] ℝ) := fun i => ContinuousLinearMap.proj i
  let form : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ) := fun a => ∑ i, a i • ev i
  have hform : ∀ a y, form a y = ∑ i, a i*y i := by
    intro a y; simp [form, ev]
  constructor
  · let L : (ι → ℝ) →L[ℝ] ((Unit → ℝ) × (Fin 2 → ℝ)) :=
      (ContinuousLinearMap.pi fun _ => form r).prod
        (ContinuousLinearMap.pi fun j => form (if j = 0 then p else q))
    have h3 := hj.map_fun L
    have h4 : HasGaussianLaw (fun ω => ((fun _ : Unit => ∑ i, r i*X i ω),
        fun j : Fin 2 => ∑ i, (if j = 0 then p else q) i*X i ω)) Q := by
      refine h3.congr (Filter.Eventually.of_forall fun ω => ?_)
      refine Prod.ext ?_ ?_
      · funext _; exact hform _ _
      · funext j; exact hform _ _
    have h5 := HasGaussianLaw.indepFun_of_covariance_eval
      (X := fun (_ : Unit) ω => ∑ i, r i*X i ω)
      (Y := fun (j : Fin 2) ω => ∑ i, (if j = 0 then p else q) i*X i ω) h4 (by
        intro _ j; rw [hcov]; fin_cases j
        · simpa using h1
        · simpa using h2)
    have m1 : Measurable (fun f : Unit → ℝ => f ()) := measurable_pi_apply ()
    have m2 : Measurable (fun f : Fin 2 → ℝ => (f 0, f 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have h6 := h5.comp m1 m2
    exact h6
  · have h3 : HasGaussianLaw (fun ω => ∑ i, r i*X i ω) Q := by
      refine (hj.map_fun (form r)).congr (Filter.Eventually.of_forall fun ω => ?_)
      exact hform _ _
    refine ⟨h3.aemeasurable, ?_⟩
    rw [h3.map_eq_gaussianReal]
    congr 1
    · rw [integral_finsetSum _ (fun i _ => ((hL i).const_mul _).integrable (by norm_num))]
      simp_rw [integral_const_mul, hmean]; simp
    · congr 1
      rw [← covariance_self h3.aemeasurable, hcov]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The random variables of the model: `v`, the noise `z`, the errors `e n` of the signals. -/
def family {n : ℕ} {Ω : Type*} (v z : Ω → ℝ) (e : Fin n → Ω → ℝ) :
    Option (Option (Fin n)) → Ω → ℝ
  | none => v
  | some none => z
  | some (some j) => e j

structure Randomness (A : Model) {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (v z : Ω → ℝ) (e : Fin A.N → Ω → ℝ) : Prop where
  law_v : HasLaw v (gaussianReal 0 (Real.toNNReal (1/A.tv))) Q
  law_z : HasLaw z (gaussianReal A.zb (Real.toNNReal A.s2)) Q
  law_e : ∀ n, HasLaw (e n) (gaussianReal 0 (Real.toNNReal (1/A.te))) Q
  indep : iIndepFun (family v z e) Q

/-- `gauss_split` for the variables of the model, `z` measured from its mean. -/
theorem model_split {A : Model} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {v z : Ω → ℝ} {e : Fin A.N → Ω → ℝ} (H : Randomness A Q v z e)
    (rv rz pv pz qv qz : ℝ) (re pe qe : Fin A.N → ℝ)
    (h1 : rv*pv*(1/A.tv)+(rz*pz*A.s2+∑ j, re j*pe j*(1/A.te)) = 0)
    (h2 : rv*qv*(1/A.tv)+(rz*qz*A.s2+∑ j, re j*qe j*(1/A.te)) = 0) :
    IndepFun (fun ω => rv*v ω+(rz*(z ω-A.zb)+∑ j, re j*e j ω))
      (fun ω => (pv*v ω+(pz*(z ω-A.zb)+∑ j, pe j*e j ω),
        qv*v ω+(qz*(z ω-A.zb)+∑ j, qe j*e j ω))) Q ∧
    HasLaw (fun ω => rv*v ω+(rz*(z ω-A.zb)+∑ j, re j*e j ω))
      (gaussianReal 0 (Real.toNNReal
        (rv^2*(1/A.tv)+(rz^2*A.s2+∑ j, re j^2*(1/A.te))))) Q := by
  have htv := A.htv; have hte := A.hte; have hs2 := A.hs2
  have hz : HasLaw (fun ω => z ω-A.zb) (gaussianReal 0 (Real.toNNReal A.s2)) Q := by
    refine ⟨H.law_z.aemeasurable.sub_const _, ?_⟩
    have h3 : Q.map (fun ω => z ω-A.zb) = (Q.map z).map (fun x => x-A.zb) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) H.law_z.aemeasurable]; rfl
    rw [h3, H.law_z.map_eq, gaussianReal_map_sub_const, sub_self]
  have hi : iIndepFun (family v (fun ω => z ω-A.zb) e) Q := by
    have := H.indep.comp (fun o x => match o with
      | some none => x-A.zb
      | _ => x) (by
        rintro (_ | _ | _)
        · exact measurable_id
        · exact measurable_id.sub_const _
        · exact measurable_id)
    convert this using 1
    funext o
    rcases o with _ | _ | _ <;> rfl
  let mk : ℝ → ℝ → (Fin A.N → ℝ) → Option (Option (Fin A.N)) → ℝ := fun a b c o => match o with
    | none => a
    | some none => b
    | some (some j) => c j
  have := gauss_split (X := family v (fun ω => z ω-A.zb) e)
    (s := mk (1/A.tv) A.s2 fun _ => 1/A.te)
    (by rintro (_ | _ | _) <;> simp only [mk] <;> positivity)
    (by rintro (_ | _ | j)
        · exact H.law_v
        · exact hz
        · exact H.law_e j) hi (mk rv rz re) (mk pv pz pe) (mk qv qz qe)
    (by simp only [Fintype.sum_option, mk]; exact h1) (by simp only [Fintype.sum_option, mk]; exact h2)
  simp only [Fintype.sum_option, mk, family] at this
  exact this

theorem wt_mul (A : Model) (S : Profile) {k : ℝ} (hk : 0 ≤ k) :
    A.wt S k*(k*S.b^2/A.te+A.s2) = k*S.b := by
  have := A.hte; have := A.hs2
  unfold Model.wt; exact div_mul_cancel₀ _ (by positivity)

/-- **Beliefs of the informed.** Speculator `n` sees his signal `v + e n` and, through his residual
supply line, `w = b * (the other signals) + z`. -/
theorem belief_informed {A : Model} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {v z : Ω → ℝ} {e : Fin A.N → Ω → ℝ} (H : Randomness A Q v z e) (S : Profile) (n : Fin A.N) :
    let w := fun ω => S.b*∑ j ∈ Finset.univ.erase n, (v ω+e j ω)+z ω
    IndepFun (fun ω => v ω-A.meanI S (v ω+e n ω) (w ω)) (fun ω => (v ω+e n ω, w ω)) Q ∧
    HasLaw (fun ω => v ω-A.meanI S (v ω+e n ω) (w ω))
      (gaussianReal 0 (Real.toNNReal (1/A.precI S))) Q := by
  intro w
  classical
  have hN : 1 ≤ A.N := by have := n.2; omega
  have hk : (0:ℝ) ≤ (A.N:ℝ)-1 := by have : (1:ℝ) ≤ A.N := by exact_mod_cast hN
                                    linarith
  have hp := Model.precI_pos (S := S) hN
  have hW := wt_mul A S hk
  have htv := A.htv.ne'; have hte := A.hte.ne'; have hp' := hp.ne'
  have hpe : A.precI S = A.tv+A.te+((A.N:ℝ)-1)*S.b*A.wt S ((A.N:ℝ)-1) := rfl
  set W := A.wt S ((A.N:ℝ)-1) with hWd
  set t := A.precI S with ht
  have hc : ((Finset.univ.erase n).card : ℝ) = (A.N:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN]; simp
  have split : ∀ g : Fin A.N → ℝ, ∑ j, g j = g n+∑ j ∈ Finset.univ.erase n, g j :=
    fun g => (Finset.add_sum_erase _ g (Finset.mem_univ n)).symm
  have sw : ∀ (a b : ℝ) (g : ℝ → Fin A.N → ℝ),
      ∑ j ∈ Finset.univ.erase n, g (if j = n then a else b) j
        = ∑ j ∈ Finset.univ.erase n, g b j := by
    intro a b g
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  have key := model_split H (A.tv/t) (-W/t) 1 0 (((A.N:ℝ)-1)*S.b) 1
    (fun j => if j = n then -A.te/t else -W*S.b/t) (fun j => if j = n then 1 else 0)
    (fun j => if j = n then 0 else S.b)
    (by
      rw [split, Finset.sum_congr rfl (g := fun _ => (0:ℝ)) (fun j hj => by
        simp [Finset.ne_of_mem_erase hj])]
      simp; field_simp; ring)
    (by
      rw [split, Finset.sum_congr rfl (g := fun _ => -W*S.b/t*S.b*(1/A.te)) (fun j hj => by
        simp [Finset.ne_of_mem_erase hj]), Finset.sum_const, nsmul_eq_mul, hc]
      simp only [ite_true]
      have : A.tv/t*(((A.N:ℝ)-1)*S.b)*(1/A.tv)+(-W/t*1*A.s2+(-A.te/t*0*(1/A.te)
          +((A.N:ℝ)-1)*(-W*S.b/t*S.b*(1/A.te))))
          = (((A.N:ℝ)-1)*S.b-W*(((A.N:ℝ)-1)*S.b^2/A.te+A.s2))/t := by field_simp; ring
      rw [this, hW]; simp)
  have hvar : (A.tv/t)^2*(1/A.tv)+((-W/t)^2*A.s2
      +∑ j, (if j = n then -A.te/t else -W*S.b/t)^2*(1/A.te)) = 1/t := by
    rw [split, Finset.sum_congr rfl (g := fun _ => (-W*S.b/t)^2*(1/A.te)) (fun j hj => by
      simp [Finset.ne_of_mem_erase hj]), Finset.sum_const, nsmul_eq_mul, hc]
    simp only [ite_true]
    have : (A.tv/t)^2*(1/A.tv)+((-W/t)^2*A.s2+((-A.te/t)^2*(1/A.te)
        +((A.N:ℝ)-1)*((-W*S.b/t)^2*(1/A.te))))
        = (A.tv+A.te+W*(W*(((A.N:ℝ)-1)*S.b^2/A.te+A.s2)))/t^2 := by field_simp; ring
    rw [this, hW, div_eq_div_iff (pow_ne_zero 2 hp') hp', hpe]; ring
  rw [hvar] at key
  have hsum : ∀ ω, ∑ j ∈ Finset.univ.erase n, (v ω+e j ω)
      = ((A.N:ℝ)-1)*v ω+∑ j ∈ Finset.univ.erase n, e j ω := by
    intro ω; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  have r1 : (fun ω => A.tv/t*v ω+(-W/t*(z ω-A.zb)+∑ j, (if j = n then -A.te/t else -W*S.b/t)*e j ω))
      = fun ω => v ω-A.meanI S (v ω+e n ω) (w ω) := by
    funext ω
    rw [split, Finset.sum_congr rfl (g := fun j => -W*S.b/t*e j ω) (fun j hj => by
      simp [Finset.ne_of_mem_erase hj]), ← Finset.mul_sum]
    simp only [ite_true, w, Model.meanI, hsum]
    rw [← hWd, ← ht]
    have h3 : v ω = t*v ω/t := by field_simp
    conv_rhs => rw [h3]
    field_simp
    rw [hpe]; ring
  have r2 : (fun ω => (1*v ω+(0*(z ω-A.zb)+∑ j, (if j = n then (1:ℝ) else 0)*e j ω),
      ((A.N:ℝ)-1)*S.b*v ω+(1*(z ω-A.zb)+∑ j, (if j = n then 0 else S.b)*e j ω)))
      = fun ω => (v ω+e n ω, w ω-A.zb) := by
    funext ω
    refine Prod.ext ?_ ?_
    · simp
    · simp only [w, hsum]
      rw [split, Finset.sum_congr rfl (g := fun j => S.b*e j ω) (fun j hj => by
        simp [Finset.ne_of_mem_erase hj]), ← Finset.mul_sum]
      simp only [ite_true]; ring
  rw [r1, r2] at key
  refine ⟨?_, key.2⟩
  have h9 := key.1.comp (φ := id) (ψ := fun x : ℝ × ℝ => (x.1, x.2+A.zb)) measurable_id (by fun_prop)
  have h8 : (fun ω => (v ω+e n ω, w ω))
      = (fun x : ℝ × ℝ => (x.1, x.2+A.zb)) ∘ (fun ω => (v ω+e n ω, w ω-A.zb)) := by
    funext ω; simp
  rw [h8]; exact h9

/-- **Beliefs of the uninformed**, who see `w = b * (all signals) + z` through their residual
supply line. -/
theorem belief_uninformed {A : Model} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {v z : Ω → ℝ} {e : Fin A.N → Ω → ℝ} (H : Randomness A Q v z e) (S : Profile) :
    let w := fun ω => S.b*∑ j, (v ω+e j ω)+z ω
    IndepFun (fun ω => v ω-A.meanU S (w ω)) w Q ∧
    HasLaw (fun ω => v ω-A.meanU S (w ω)) (gaussianReal 0 (Real.toNNReal (1/A.precU S))) Q := by
  intro w
  have hp := Model.precU_pos (A := A) (S := S)
  have hW := wt_mul A S (Nat.cast_nonneg A.N)
  have htv := A.htv.ne'; have hte := A.hte.ne'; have hp' := hp.ne'
  have hpe : A.precU S = A.tv+A.N*S.b*A.wt S A.N := rfl
  set W := A.wt S A.N with hWd
  set t := A.precU S with ht
  have h0 : A.tv/t*(A.N*S.b)*(1/A.tv)+(-W/t*1*A.s2+∑ _j : Fin A.N, -W*S.b/t*S.b*(1/A.te)) = 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have : A.tv/t*(A.N*S.b)*(1/A.tv)+(-W/t*1*A.s2+(A.N:ℝ)*(-W*S.b/t*S.b*(1/A.te)))
        = (A.N*S.b-W*(A.N*S.b^2/A.te+A.s2))/t := by field_simp; ring
    rw [this, hW]; simp
  have key := model_split H (A.tv/t) (-W/t) (A.N*S.b) 1 (A.N*S.b) 1
    (fun _ => -W*S.b/t) (fun _ => S.b) (fun _ => S.b) h0 h0
  have hvar : (A.tv/t)^2*(1/A.tv)+((-W/t)^2*A.s2+∑ _j : Fin A.N, (-W*S.b/t)^2*(1/A.te)) = 1/t := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have : (A.tv/t)^2*(1/A.tv)+((-W/t)^2*A.s2+(A.N:ℝ)*((-W*S.b/t)^2*(1/A.te)))
        = (A.tv+W*(W*(A.N*S.b^2/A.te+A.s2)))/t^2 := by field_simp; ring
    rw [this, hW, div_eq_div_iff (pow_ne_zero 2 hp') hp', hpe]; ring
  rw [hvar] at key
  have hsum : ∀ ω, ∑ j, (v ω+e j ω) = A.N*v ω+∑ j, e j ω := by
    intro ω
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have r1 : (fun ω => A.tv/t*v ω+(-W/t*(z ω-A.zb)+∑ j, -W*S.b/t*e j ω))
      = fun ω => v ω-A.meanU S (w ω) := by
    funext ω
    rw [← Finset.mul_sum]
    simp only [w, Model.meanU, hsum]
    rw [← hWd, ← ht]
    have h3 : v ω = t*v ω/t := by field_simp
    conv_rhs => rw [h3]
    field_simp
    rw [hpe]; ring
  rw [r1] at key
  refine ⟨?_, key.2⟩
  have h9 := key.1.comp (φ := id) (ψ := fun x : ℝ × ℝ => x.1+A.zb) measurable_id (by fun_prop)
  have h8 : w = (fun x : ℝ × ℝ => x.1+A.zb) ∘ (fun ω =>
      (A.N*S.b*v ω+(1*(z ω-A.zb)+∑ j, S.b*e j ω), A.N*S.b*v ω+(1*(z ω-A.zb)+∑ j, S.b*e j ω))) := by
    funext ω
    have h5 : ∑ j, S.b*e j ω = S.b*∑ j, e j ω := (Finset.mul_sum _ _ _).symm
    show S.b*∑ j, (v ω+e j ω)+z ω = A.N*S.b*v ω+(1*(z ω-A.zb)+∑ j, S.b*e j ω)+A.zb
    rw [hsum, h5]; ring
  have h7 : IndepFun (fun ω => v ω-A.meanU S (w ω)) ((fun x : ℝ × ℝ => x.1+A.zb) ∘ (fun ω =>
      (A.N*S.b*v ω+(1*(z ω-A.zb)+∑ j, S.b*e j ω), A.N*S.b*v ω+(1*(z ω-A.zb)+∑ j, S.b*e j ω)))) Q := h9
  rw [← h8] at h7; exact h7

end KyleElastic

#print axioms KyleElastic.kyle_elastic_noise
#print axioms KyleElastic.no_equilibrium_excluded
#print axioms KyleElastic.belief_informed
#print axioms KyleElastic.belief_uninformed
