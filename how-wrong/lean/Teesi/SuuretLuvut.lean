import Teesi.Hinta

/-!
# T5: käänteinen suunta, eli mikä premissi Faman argumentista puuttuu

Arviot `X i : Ω → E` ovat satunnaisia (E reaalinen Banach-avaruus, esim. `ℝ` tai `ℝ^k`).
Tasapainoisen markkinan hinta `n`:llä sijoittajalla on `n⁻¹ Σ_{i<n} X i`.

* `kumoutuminen_slln` (T5): jos arviot ovat pareittain riippumattomia, samoin jakautuneita ja
  integroituvia ja **yhteisen jakauman odotusarvo on arvo `v`** (virheet `X i - v` keskimäärin
  nolla), hinta suppenee arvoon melkein varmasti. Tämä on Mathlibin `strong_law_ae`.
* `kumoutuminen_iff` (T5, tarkka muoto): samoilla oletuksilla hinta suppenee arvoon melkein
  varmasti **jos ja vain jos** `𝔼 X 0 = v`. Riippumattomuus ja lukumäärä eivät riitä: puuttuva
  premissi on, että arvioiden yhteinen jakauma on keskitetty arvoon.
* `riippumattomuus_ei_korvaa_kattavuutta` (T2 + T5): jos arviot ovat melkein varmasti
  joukossa `S` ja `v ∉ closure (convexHull ℝ S)`, hinta ei suppene arvoon melkein varmasti,
  vaikka sijoittajat olisivat täysin riippumattomia ja `n → ∞`.
-/

open MeasureTheory ProbabilityTheory Filter Finset

namespace Teesi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tasapainoisen markkinan hinta `n`:llä ensimmäisellä sijoittajalla. -/
noncomputable def tasahinta (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω

/-- **T5 (riittävä ehto).** Riippumattomat, samoin jakautuneet, integroituvat arviot, joiden
odotusarvo on `v`: hinta suppenee arvoon melkein varmasti. -/
theorem kumoutuminen_slln (X : ℕ → Ω → E) (hint : Integrable (X 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {v : E} (hv : ∫ ω, X 0 ω ∂μ = v) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => tasahinta X n ω) atTop (nhds v) := by
  have := strong_law_ae X hint hindep hident
  rw [hv] at this
  exact this

/-- **T5 (tarkka muoto).** Samoilla oletuksilla (todennäköisyysmitta) hinta suppenee arvoon
melkein varmasti täsmälleen silloin, kun arvioiden yhteinen odotusarvo on arvo. -/
theorem kumoutuminen_iff [IsProbabilityMeasure μ] (X : ℕ → Ω → E)
    (hint : Integrable (X 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (v : E) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => tasahinta X n ω) atTop (nhds v)) ↔ ∫ ω, X 0 ω ∂μ = v := by
  constructor
  · intro h
    have hs := strong_law_ae X hint hindep hident
    obtain ⟨ω, h1, h2⟩ := (h.and hs).exists
    exact tendsto_nhds_unique h2 h1
  · exact kumoutuminen_slln X hint hindep hident

/-- **T2 + T5: riippumattomuus ei korvaa kattavuutta.** Jos jokainen arvio on melkein varmasti
joukossa `S` ja arvo `v` ei kuulu `S`:n konveksin verhon sulkeumaan, hinta ei melkein varmasti
suppene arvoon, vaikka arviot olisivat riippumattomia ja samoin jakautuneita ja `n → ∞`. -/
theorem riippumattomuus_ei_korvaa_kattavuutta [IsProbabilityMeasure μ] (X : ℕ → Ω → E)
    (hint : Integrable (X 0) μ)
    (hindep : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {S : Set E}
    (hS : ∀ᵐ ω ∂μ, X 0 ω ∈ S) {v : E} (hv : v ∉ closure (convexHull ℝ S)) :
    ∀ᵐ ω ∂μ, ¬ Tendsto (fun n => tasahinta X n ω) atTop (nhds v) := by
  have hmem : ∫ ω, X 0 ω ∂μ ∈ closure (convexHull ℝ S) :=
    (convex_convexHull ℝ S).closure.integral_mem isClosed_closure
      (hS.mono fun ω h => subset_closure (subset_convexHull ℝ S h)) hint
  filter_upwards [strong_law_ae X hint hindep hident] with ω hω hvω
  exact hv (tendsto_nhds_unique hω hvω ▸ hmem)

end Teesi
