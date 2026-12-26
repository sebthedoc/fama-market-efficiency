import XW.LawTrunc
import KX.Statement

/-!
A general generator on `(θ, W)`, used for both models:
`dθ = -λ (θ - m) dt + σ dz₃`, `dW/W = (|η|² - δ) dt + η₁ dz₁ + η₂ dz₂ + η₃ dz₃`,
the wealth of a trader with log utility: `η` is the Sharpe vector, `δ = ρ - r`.
Then the abstract facts `Core` from which Steps 3 to 5 follow.
-/

open Filter Topology XW

noncomputable section

namespace KX

/-- Mean reversion, mean and volatility of `θ`; `δ = ρ - r`; the Sharpe vector. -/
structure Gen where
  (lam m σ δ : ℝ)
  (η1 η2 η3 : ℝ × ℝ → ℝ)

namespace Gen
variable (G : Gen)

/-- `|η|²`. -/
def sq (p : ℝ × ℝ) : ℝ := (G.η1 p)^2 + (G.η2 p)^2 + (G.η3 p)^2

/-- The generator. -/
def L (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(G.lam*(p.1 - G.m))*Dy f p + p.2*(G.sq p - G.δ)*DW f p + G.σ^2/2*Dy (Dy f) p
    + p.2^2*G.sq p/2*DW (DW f) p + G.σ*(p.2*G.η3 p)*DW (Dy f) p

/-- Loadings of `f(θ, W)`. -/
def v1 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := DW f p*(p.2*G.η1 p)
def v2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := DW f p*(p.2*G.η2 p)
def v3 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := G.σ*Dy f p + DW f p*(p.2*G.η3 p)

/-- `|loadings of f|²`. -/
def vsq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (G.v1 f p)^2 + (G.v2 f p)^2 + (G.v3 f p)^2

variable {G} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

lemma sq_nonneg' : 0 ≤ G.sq p := by unfold sq; positivity
lemma vsq_nonneg : 0 ≤ G.vsq f p := by unfold vsq; positivity

lemma L_congr (h : f =ᶠ[𝓝 p] g) : G.L f p = G.L g p := by
  have h1 : Dy f =ᶠ[𝓝 p] Dy g := by
    filter_upwards [h.eventuallyEq_nhds] with q hq using Dy_congr hq
  have h2 : DW f =ᶠ[𝓝 p] DW g := by
    filter_upwards [h.eventuallyEq_nhds] with q hq using DW_congr hq
  unfold L
  rw [h1.eq_of_nhds, h2.eq_of_nhds, Dy_congr h1, DW_congr h1, DW_congr h2]

lemma L_add (hf : C2 f p) (hg : C2 g p) : G.L (fun q => f q + g q) p = G.L f p + G.L g p := by
  have e1 : Dy (fun q => f q + g q) =ᶠ[𝓝 p] fun q => Dy f q + Dy g q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using Dy_add h1 h2
  have e2 : DW (fun q => f q + g q) =ᶠ[𝓝 p] fun q => DW f q + DW g q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using DW_add h1 h2
  unfold L
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2,
    Dy_add hf.dy hg.dy, DW_add hf.dy hg.dy, DW_add hf.dw hg.dw]
  ring

/-- The product rule of Ito. -/
lemma L_mul (hf : C2 f p) (hg : C2 g p) : G.L (fun q => f q * g q) p =
    f p*G.L g p + g p*G.L f p + (G.v1 f p*G.v1 g p + G.v2 f p*G.v2 g p + G.v3 f p*G.v3 g p) := by
  have e1 : Dy (fun q => f q * g q) =ᶠ[𝓝 p] fun q => f q*Dy g q + g q*Dy f q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using Dy_mul h1 h2
  have e2 : DW (fun q => f q * g q) =ᶠ[𝓝 p] fun q => f q*DW g q + g q*DW f q := by
    filter_upwards [hf.ev, hg.ev] with q h1 h2 using DW_mul h1 h2
  unfold L
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2,
    Dy_add (hf.diff.fun_mul hg.dy) (hg.diff.fun_mul hf.dy),
    DW_add (hf.diff.fun_mul hg.dy) (hg.diff.fun_mul hf.dy),
    DW_add (hf.diff.fun_mul hg.dw) (hg.diff.fun_mul hf.dw),
    Dy_mul hf.diff hg.dy, Dy_mul hg.diff hf.dy, DW_mul hf.diff hg.dy, DW_mul hg.diff hf.dy,
    DW_mul hf.diff hg.dw, DW_mul hg.diff hf.dw]
  unfold v1 v2 v3 sq
  ring

lemma L_const (c : ℝ) : G.L (fun _ => c) p = 0 := by
  have e1 : Dy (fun _ : ℝ × ℝ => c) = fun _ => 0 := funext fun q => Dy_const c
  have e2 : DW (fun _ : ℝ × ℝ => c) = fun _ => 0 := funext fun q => DW_const c
  unfold L; rw [e1, e2, Dy_const, DW_const]; ring

lemma L_cmul (c : ℝ) (hf : C2 f p) : G.L (fun q => c * f q) p = c*G.L f p := by
  rw [L_mul contDiffAt_const hf, L_const]
  unfold v1 v2 v3; rw [Dy_const, DW_const]; ring

/-- `L` on a function of `θ` alone. -/
lemma L_fst {h h' h'' : ℝ → ℝ} (H : ∀ y, HasDerivAt h (h' y) y) (H' : ∀ y, HasDerivAt h' (h'' y) y) :
    G.L (fun q => h q.1) p = -(G.lam*(p.1 - G.m))*h' p.1 + G.σ^2/2*h'' p.1 := by
  have e1 : Dy (fun q : ℝ × ℝ => h q.1) = fun q => h' q.1 := funext fun q => Dy_fst (H q.1)
  have e2 : DW (fun q : ℝ × ℝ => h q.1) = fun _ => 0 := funext fun q => DW_fst (H q.1)
  unfold L; rw [e1, e2, DW_const, Dy_fst (H' p.1), DW_fst (H' p.1)]; ring

/-- `L` on a function of `W` alone. -/
lemma L_snd {h h' : ℝ → ℝ} {h'' : ℝ} (H : ∀ᶠ w in 𝓝 p.2, HasDerivAt h (h' w) w)
    (H' : HasDerivAt h' h'' p.2) : G.L (fun q => h q.2) p =
      p.2*(G.sq p - G.δ)*h' p.2 + p.2^2*G.sq p/2*h'' := by
  have H2 := continuous_snd.continuousAt.eventually H
  have e1 : Dy (fun q : ℝ × ℝ => h q.2) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [H2] with q hq using Dy_snd hq
  have e2 : DW (fun q : ℝ × ℝ => h q.2) =ᶠ[𝓝 p] fun q => h' q.2 := by
    filter_upwards [H2] with q hq using DW_snd hq
  unfold L
  rw [e1.eq_of_nhds, e2.eq_of_nhds, Dy_congr e1, DW_congr e1, DW_congr e2, Dy_const, DW_const,
    DW_snd H']
  ring

lemma L_le_zero_of_max (hf : C2 f p) (hm : IsLocalMax f p) : G.L f p ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := second_order_max hf hm
  have a := h3 G.σ (p.2*G.η3 p)
  have b := h3 0 (p.2*G.η1 p)
  have c := h3 0 (p.2*G.η2 p)
  unfold L sq; rw [h1, h2]; nlinarith

end Gen

/-- `H = (k_A X_A² + k_B X_B²)/2`. -/
def HH (P : Par) (XA XB : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (P.kA*(XA p*XA p) + P.kB*(XB p*XB p))/2

/-- `f_A = (λ+r)(θ-θbar) + r θbar`, `f_B = r θbar_B`. -/
def fA (P : Par) (p : ℝ × ℝ) : ℝ := (P.lam+P.r)*(p.1 - P.θbar) + P.r*P.θbar
def fB (P : Par) : ℝ := P.r*P.θB

/-- `k_A f_A² + k_B f_B² ≤ s2 (θ-θbar)² + s0`. -/
def s2 (P : Par) : ℝ := 2*P.kA*(P.lam+P.r)^2
def s0 (P : Par) : ℝ := 2*P.kA*P.r^2*P.θbar^2 + P.kB*P.r^2*P.θB^2

/-- The generator for the parameters `P` and a Sharpe vector. -/
def Par.G (P : Par) (η1 η2 η3 : ℝ × ℝ → ℝ) : Gen := ⟨P.lam, P.θbar, P.σ, P.ρ - P.r, η1, η2, η3⟩

/-- The facts used by Steps 3 to 5: Steps 1 and 2 of PROOF.md. No equation of the print is needed
after them. `α (θ-θbar)² + c` is the bound of Step 2. -/
structure Core (P : Par) (η1 η2 η3 XA XB : ℝ × ℝ → ℝ) (α c : ℝ) : Prop where
  adm : P.Admissible
  α0 : 0 ≤ α
  c0 : 0 ≤ c
  smoothA : ∀ p ∈ pos, C2 XA p
  smoothB : ∀ p ∈ pos, C2 XB p
  cη1 : ContinuousOn η1 pos
  cη2 : ContinuousOn η2 pos
  cη3 : ContinuousOn η3 pos
  /-- `1/A = 1 - H_W > 0` -/
  den : ∀ p ∈ pos, DW (HH P XA XB) p < 1
  /-- `W η = X_A s_A + X_B s_B` -/
  eta1 : ∀ p ∈ pos, p.2*η1 p = P.σF*XA p + (P.G η1 η2 η3).v1 (HH P XA XB) p
  eta2 : ∀ p ∈ pos, p.2*η2 p = P.σF*XB p + (P.G η1 η2 η3).v2 (HH P XA XB) p
  eta3 : ∀ p ∈ pos, p.2*η3 p = -(P.kA*P.σ*XA p) + (P.G η1 η2 η3).v3 (HH P XA XB) p
  /-- (I2) -/
  genH : ∀ p ∈ pos, (P.G η1 η2 η3).L (HH P XA XB) p = 2*P.r*HH P XA XB p
    - (P.kA*(XA p*fA P p) + P.kB*(XB p*fB P)) + p.2*(P.G η1 η2 η3).sq p
    + (P.kA*(P.G η1 η2 η3).vsq XA p + P.kB*(P.G η1 η2 η3).vsq XB p)/2
  /-- Step 2 -/
  bd : ∀ p ∈ pos, HH P XA XB p ≤ α*(p.1 - P.θbar)^2 + c
  zero : ∀ R ε : ℝ, 0 < ε → ∃ δ > 0, ∀ p ∈ pos, |p.1| ≤ R → p.2 < δ → HH P XA XB p < ε

end KX
