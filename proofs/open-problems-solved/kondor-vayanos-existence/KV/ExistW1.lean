import KV.WCoef
import KV.LinODE
import KV.Calc

/-!
# Existence for the linear equation (W): comparison, basis from data at 0, compactness of two numbers
-/

open Filter Topology Set
open scoped NNReal

namespace KV

/-- No negative dip: if a negative value of `g` with `g' = 0` forces `g'' < 0`, then `g` has no
negative value lying below the values at two surrounding points. -/
lemma no_dip {g g₁ g₂ : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g₁ y) y) (hg₁ : ∀ y, HasDerivAt g₁ (g₂ y) y)
    {a b y₀ : ℝ} (ha : a < y₀) (hb : y₀ < b)
    (hop : ∀ y ∈ Ioo a b, g y < 0 → g₁ y = 0 → g₂ y < 0) (h0 : g y₀ < 0)
    (hga : g y₀ < g a) (hgb : g y₀ < g b) : False := by
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ha.trans hb).le)
    (fun y _ => (hg y).continuousAt.continuousWithinAt : ContinuousOn g (Icc a b))
  have h1 : g m ≤ g y₀ := hmin ⟨ha.le, hb.le⟩
  have ham : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
  have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have hloc : IsLocalMin g m := hmin.isLocalMin (Icc_mem_nhds ham hmb)
  have h2 : g₁ m = 0 := hloc.hasDerivAt_eq_zero (hg m)
  exact not_isLocalMin (Eventually.of_forall hg) h2 (hg₁ m)
    (hop m ⟨ham, hmb⟩ (by linarith) h2) hloc

/-- `g` does not end below zero along `l`. -/
def EndNonneg (g : ℝ → ℝ) (l : Filter ℝ) : Prop := ∀ ε > 0, ∀ᶠ y in l, -ε < g y

lemma EndNonneg.of_tendsto {g : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto g l (𝓝 0)) : EndNonneg g l :=
  fun ε hε => h.eventually (lt_mem_nhds (by linarith))

lemma EndNonneg.of_nonneg {g : ℝ → ℝ} {l : Filter ℝ} (h : ∀ᶠ y in l, 0 ≤ g y) : EndNonneg g l :=
  fun ε hε => h.mono fun y hy => by linarith

section
variable {g g₁ g₂ : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g₁ y) y) (hg₁ : ∀ y, HasDerivAt g₁ (g₂ y) y)
include hg hg₁

lemma nonneg_Icc {a b : ℝ} (hop : ∀ y ∈ Ioo a b, g y < 0 → g₁ y = 0 → g₂ y < 0)
    (ha : 0 ≤ g a) (hb : 0 ≤ g b) : ∀ y ∈ Icc a b, 0 ≤ g y := by
  intro y hy
  by_contra hn; push Not at hn
  have h1 : a < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  have h2 : y < b := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
  exact no_dip hg hg₁ h1 h2 hop hn (by linarith) (by linarith)

lemma nonneg_Ici {a : ℝ} (hop : ∀ y > a, g y < 0 → g₁ y = 0 → g₂ y < 0)
    (ha : 0 ≤ g a) (hb : EndNonneg g atTop) : ∀ y ≥ a, 0 ≤ g y := by
  intro y hy
  by_contra hn; push Not at hn
  have h1 : a < y := lt_of_le_of_ne hy (by rintro rfl; linarith)
  obtain ⟨b, hb1, hb2⟩ := ((hb (-g y) (by linarith)).and (eventually_gt_atTop y)).exists
  exact no_dip hg hg₁ h1 hb2 (fun z hz => hop z hz.1) hn (by linarith) (by linarith)

lemma nonneg_Iic {b : ℝ} (hop : ∀ y < b, g y < 0 → g₁ y = 0 → g₂ y < 0)
    (hb : 0 ≤ g b) (ha : EndNonneg g atBot) : ∀ y ≤ b, 0 ≤ g y := by
  intro y hy
  by_contra hn; push Not at hn
  have h1 : y < b := lt_of_le_of_ne hy (by rintro rfl; linarith)
  obtain ⟨a, ha1, ha2⟩ := ((ha (-g y) (by linarith)).and (eventually_lt_atBot y)).exists
  exact no_dip hg hg₁ ha2 h1 (fun z hz => hop z hz.2) hn (by linarith) (by linarith)
end

namespace Params
variable {p : Params} {X : ℝ → ℝ}

/-- `w' = v` and `b (w'' + w') + (ρ - r) w' - r w + h = 0`. -/
structure LSol (p : Params) (X h w v : ℝ → ℝ) : Prop where
  dw : ∀ y, HasDerivAt w (v y) y
  dv : ∀ y, HasDerivAt v (-v y + (p.r * w y - (p.ρ - p.r) * v y - h y) / p.bfun X y) y

lemma LSol.comb {h w₀ w₁ w₂ v₀ v₁ v₂ : ℝ → ℝ} (H₀ : p.LSol X h w₀ v₀)
    (H₁ : p.LSol X (fun _ => 0) w₁ v₁) (H₂ : p.LSol X (fun _ => 0) w₂ v₂) (s t : ℝ) :
    p.LSol X h (fun y => w₀ y + s * w₁ y + t * w₂ y) (fun y => v₀ y + s * v₁ y + t * v₂ y) where
  dw y := ((H₀.dw y).add ((H₁.dw y).const_mul s)).add ((H₂.dw y).const_mul t)
  dv y := by
    refine (((H₀.dv y).add ((H₁.dv y).const_mul s)).add ((H₂.dv y).const_mul t)).congr_deriv ?_
    ring

/-- Data at 0 give a global solution. -/
lemma exists_LSol (hX : p.IsX X) {h : ℝ → ℝ} (hh : Continuous h) (w₀ v₀ : ℝ) :
    ∃ w v, p.LSol X h w v ∧ w 0 = w₀ ∧ v 0 = v₀ := by
  have hb := hX.b_cont
  have hb0 : ∀ y, p.bfun X y ≠ 0 := fun y => (hX.b_pos y).ne'
  have hr := p.r_pos
  have hd : 0 < p.ρ - p.r := sub_pos.mpr p.r_lt_ρ
  obtain ⟨x, hx0, hx⟩ := ode_global_lin
    (f := fun t x => (x.2, -x.2 + (p.r * x.1 - (p.ρ - p.r) * x.2 - h t) / p.bfun X t))
    (fun x => by
      exact continuous_const.prodMk (continuous_const.add
        ((continuous_const.sub hh).div hb hb0)))
    (fun n => by
      -- `1/b ≤ 1/b(-n)`
      have hbn := hX.b_pos (-(n : ℝ))
      obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = 1 + (p.r + (p.ρ - p.r)) / p.bfun X (-(n : ℝ)) :=
        ⟨⟨_, by positivity⟩, rfl⟩
      refine ⟨K, fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      have hbt : p.bfun X (-(n : ℝ)) ≤ p.bfun X t := hX.b_mono.monotone (abs_le.mp ht).1
      rw [hK, Prod.dist_eq, Prod.dist_eq]; simp only [Real.dist_eq]
      set D := max |x.1 - y.1| |x.2 - y.2| with hD
      have h1 : |x.1 - y.1| ≤ D := le_max_left _ _
      have h2 : |x.2 - y.2| ≤ D := le_max_right _ _
      have hD0 : 0 ≤ D := (abs_nonneg _).trans h1
      have hq : 0 ≤ (p.r + (p.ρ - p.r)) / p.bfun X (-(n : ℝ)) := by positivity
      refine max_le (h2.trans (by nlinarith)) ?_
      have e : -x.2 + (p.r * x.1 - (p.ρ - p.r) * x.2 - h t) / p.bfun X t
          - (-y.2 + (p.r * y.1 - (p.ρ - p.r) * y.2 - h t) / p.bfun X t)
          = -(x.2 - y.2) + (p.r * (x.1 - y.1) - (p.ρ - p.r) * (x.2 - y.2)) / p.bfun X t := by ring
      rw [e]
      have h3 : |p.r * (x.1 - y.1) - (p.ρ - p.r) * (x.2 - y.2)| ≤ (p.r + (p.ρ - p.r)) * D := by
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith
      have h4 : |(p.r * (x.1 - y.1) - (p.ρ - p.r) * (x.2 - y.2)) / p.bfun X t|
          ≤ (p.r + (p.ρ - p.r)) * D / p.bfun X (-(n : ℝ)) := by
        rw [abs_div, abs_of_pos (hX.b_pos t)]
        gcongr
      calc _ ≤ |-(x.2 - y.2)| + _ := abs_add_le _ _
        _ ≤ D + (p.r + (p.ρ - p.r)) * D / p.bfun X (-(n : ℝ)) := by
            rw [abs_neg]; exact add_le_add h2 h4
        _ = _ := by ring) (w₀, v₀)
  refine ⟨fun t => (x t).1, fun t => (x t).2, ⟨fun y => ?_, fun y => ?_⟩, by simp [hx0], by simp [hx0]⟩
  · exact (hasFDerivAt_fst.comp_hasDerivAt y (hx y))
  · exact (hasFDerivAt_snd.comp_hasDerivAt y (hx y))

/-- Upper solution of the equation with source `h`, at `y`. -/
def Sup (p : Params) (X h φ φ₁ φ₂ : ℝ → ℝ) (y : ℝ) : Prop :=
  p.bfun X y * (φ₂ y + φ₁ y) + (p.ρ - p.r) * φ₁ y - p.r * φ y + h y ≤ 0

/-- Lower solution. -/
def Sub (p : Params) (X h φ φ₁ φ₂ : ℝ → ℝ) (y : ℝ) : Prop :=
  0 ≤ p.bfun X y * (φ₂ y + φ₁ y) + (p.ρ - p.r) * φ₁ y - p.r * φ y + h y

/-- The dip condition for `φ - w`. -/
lemma Sup.op (hX : p.IsX X) {h w v φ φ₁ φ₂ : ℝ → ℝ} {y : ℝ} (hφ : p.Sup X h φ φ₁ φ₂ y)
    (h0 : φ y - w y < 0) (h1 : φ₁ y - v y = 0) :
    φ₂ y - (-v y + (p.r * w y - (p.ρ - p.r) * v y - h y) / p.bfun X y) < 0 := by
  have hb := hX.b_pos y
  have hr := p.r_pos
  have e : v y = φ₁ y := by linarith
  unfold Sup at hφ
  rw [e, sub_neg, neg_add_eq_sub, lt_sub_iff_add_lt, lt_div_iff₀ hb]
  nlinarith

lemma Sub.op (hX : p.IsX X) {h w v φ φ₁ φ₂ : ℝ → ℝ} {y : ℝ} (hφ : p.Sub X h φ φ₁ φ₂ y)
    (h0 : w y - φ y < 0) (h1 : v y - φ₁ y = 0) :
    (-v y + (p.r * w y - (p.ρ - p.r) * v y - h y) / p.bfun X y) - φ₂ y < 0 := by
  have hb := hX.b_pos y
  have hr := p.r_pos
  have e : v y = φ₁ y := by linarith
  unfold Sub at hφ
  rw [e, sub_neg, neg_add_eq_sub, sub_lt_iff_lt_add, div_lt_iff₀ hb]
  nlinarith

/-- The dip condition for `w` itself, with a source that is not negative. -/
lemma LSol.op0 (hX : p.IsX X) {h w v : ℝ → ℝ} {y : ℝ} (hh : 0 ≤ h y) (h0 : w y < 0) (h1 : v y = 0) :
    -v y + (p.r * w y - (p.ρ - p.r) * v y - h y) / p.bfun X y < 0 := by
  have hr := p.r_pos
  rw [h1, neg_zero, zero_add, mul_zero, sub_zero]
  exact div_neg_of_neg_of_pos (by nlinarith) (hX.b_pos y)

lemma LSol.neg {w v : ℝ → ℝ} (H : p.LSol X (fun _ => 0) w v) :
    p.LSol X (fun _ => 0) (fun y => -w y) (fun y => -v y) where
  dw y := (H.dw y).neg
  dv y := (H.dv y).neg.congr_deriv (by ring)

lemma LSol.nonneg (hX : p.IsX X) {h w v : ℝ → ℝ} (H : p.LSol X h w v) (hh : ∀ y, 0 ≤ h y)
    {a b : ℝ} (ha : w a = 0) (hb : w b = 0) : ∀ y ∈ Icc a b, 0 ≤ w y :=
  nonneg_Icc H.dw H.dv (fun y _ h0 h1 => LSol.op0 hX (hh y) h0 h1) ha.ge hb.ge

end Params
end KV
