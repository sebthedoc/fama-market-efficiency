import Teesi.Esimerkit

/-!
# Paperin lauseet sellaisinaan

* Theorem 1 (i): `theorem1_i` (A0-muoto: hinta mikä tahansa piste verhossa) ja
  `hinta_tuki_convexHull` (painotettu keskiarvo toteuttaa A0:n tuella `{i | wᵢ > 0}`).
* Theorem 1 (ii): `theorem1_ii` (arviot joukossa `S`, raja ei riipu `N`:stä, `w`:stä
  eikä jakaumasta; satunnainen `S` = sama lause jokaisella `ω`).
* Theorem 1 (iii): `hinta_identiteetti` / `theorem1_iii`.
* Theorem 1 (iv): `theorem1_iv` (`Xᵢ ≥ V + a` ⇒ `p - V ≥ a`).
* Proposition 1: `prop1_valissa` (nettokysyntöjen summa nolla ⇒ `min Xᵢ ≤ p ≤ max Xᵢ`, ja `p`
  on arvostusten verhossa) ja `prop1_lineaarinen` (lineaarinen kysyntä ⇒ `p = Σ wᵢ Xᵢ`).
* Proposition 3: `prop3_valikoituminen` (painoprosessi `w_t` mikä tahansa, raja joka `t`).
-/

open Finset

namespace Teesi

universe u
variable {ι : Type u} [Fintype ι]

section Yleinen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 1 (i), A0-muoto.** Jos hinta on arvostusten konveksissa verhossa (A0), sen etäisyys
arvosta on vähintään arvon etäisyys verhosta. -/
theorem theorem1_i {T : Set E} {p : E} (hA0 : p ∈ convexHull ℝ T) (V : E) :
    Metric.infDist V (convexHull ℝ T) ≤ ‖p - V‖ := by
  rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem hA0

/-- Painotettu keskiarvo toteuttaa A0:n: se on positiivisen painon saaneiden arvostusten
verhossa. -/
theorem hinta_tuki_convexHull (P : Populaatio ι E) :
    hinta P ∈ convexHull ℝ (P.arvio '' {i | 0 < P.paino i}) := by
  classical
  have hsplit : hinta P = ∑ i ∈ univ.filter (fun i => 0 < P.paino i), P.paino i • P.arvio i := by
    rw [hinta, Finset.sum_filter_of_ne]
    intro i _ hne
    rcases (P.paino_nonneg i).lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h, zero_smul]) hne
  have hsum : ∑ i ∈ univ.filter (fun i => 0 < P.paino i), P.paino i = 1 := by
    rw [← P.paino_summa, Finset.sum_filter_of_ne]
    intro i _ hne
    exact lt_of_le_of_ne (P.paino_nonneg i) (Ne.symm hne)
  rw [hsplit]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => P.paino_nonneg i) hsum fun i hi => ?_
  exact subset_convexHull ℝ _ ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩

/-- **Theorem 1 (i)** painotetulle keskiarvolle: tuen verhon etäisyys rajoittaa virhettä. -/
theorem theorem1_i_hinta (P : Populaatio ι E) (V : E) :
    Metric.infDist V (convexHull ℝ (P.arvio '' {i | 0 < P.paino i})) ≤ ‖hinta P - V‖ :=
  theorem1_i (hinta_tuki_convexHull P) V

/-- **Theorem 1 (ii).** Jos arvostukset ovat joukossa `S` (A0 voimassa), virhe on vähintään
`dist(V, conv S)`, riippumatta `N`:stä, painoista ja yhteisjakaumasta. -/
theorem theorem1_ii {T S : Set E} (hTS : T ⊆ S) {p : E} (hA0 : p ∈ convexHull ℝ T) (V : E) :
    Metric.infDist V (convexHull ℝ S) ≤ ‖p - V‖ :=
  theorem1_i (convexHull_mono hTS hA0) V

/-- **Theorem 1 (iii).** Identiteettipopulaatio: `p = X₁` ja `p - V = ε₁` kaikilla `N`. -/
theorem theorem1_iii (P : Populaatio ι E) (x V : E) (h : ∀ i, P.arvio i = x) :
    hinta P = x ∧ hinta P - V = x - V := by
  rw [hinta_identiteetti P x h]; exact ⟨rfl, rfl⟩

/-- **Proposition 3 (valikoituminen toimii verhon sisällä).** Arvostukset `X` kiinteitä, painot
`w t` mikä tahansa prosessi simpleksissä (esim. varallisuusosuudet). Jokaisella `t`:llä virhe on
vähintään `dist(V, conv{Xᵢ})`. -/
theorem prop3_valikoituminen {τ : Type*} (X : ι → E) (w : τ → ι → ℝ)
    (hw0 : ∀ t i, 0 ≤ w t i) (hw1 : ∀ t, ∑ i, w t i = 1) (V : E) (t : τ) :
    Metric.infDist V (convexHull ℝ (Set.range X)) ≤
      ‖hinta (Populaatio.mk X (w t) (hw0 t) (hw1 t)) - V‖ :=
  infDist_le_virhe (Populaatio.mk X (w t) (hw0 t) (hw1 t)) (S := Set.range X)
    (fun i => Set.mem_range_self i) V

end Yleinen

/-- **Theorem 1 (iv).** Jos `m = 1` ja jokainen arvostus on `≥ V + a`, niin `p - V ≥ a`
kaikilla `N` ja painoilla. -/
theorem theorem1_iv (P : Populaatio ι ℝ) {V a : ℝ} (h : ∀ i, V + a ≤ P.arvio i) :
    a ≤ hinta P - V := by
  have := yksipuolinen (P := ⟨fun i => -P.arvio i, P.paino, P.paino_nonneg, P.paino_summa⟩)
    (v := -V) (c := a) (fun i => by simp only; linarith [h i])
  have hneg : hinta (⟨fun i => -P.arvio i, P.paino, P.paino_nonneg, P.paino_summa⟩ :
      Populaatio ι ℝ) = - hinta P := by
    simp [hinta, Finset.sum_neg_distrib]
  rw [hneg] at this
  linarith

/-- **Proposition 1 (suljettu populaatio), järjestysosa.** Nettokysyntä `x i p` on positiivinen
kun `p < Xᵢ` ja negatiivinen kun `p > Xᵢ`. Jos kysyntöjen summa hinnalla `p` on nolla, jollakin
`p ≥ Xᵢ` ja jollakin `p ≤ Xⱼ`, eli `min Xᵢ ≤ p ≤ max Xᵢ`, ja `p` on arvostusten verhossa. -/
theorem prop1_valissa [Nonempty ι] (X : ι → ℝ) (x : ι → ℝ → ℝ)
    (hpos : ∀ i p, p < X i → 0 < x i p) (hneg : ∀ i p, X i < p → x i p < 0)
    {p : ℝ} (hclear : ∑ i, x i p = 0) :
    (∃ i, X i ≤ p) ∧ (∃ j, p ≤ X j) ∧ p ∈ convexHull ℝ (Set.range X) := by
  have h1 : ∃ i, X i ≤ p := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : 0 < ∑ i, x i p :=
      Finset.sum_pos (fun i _ => hpos i p (h i)) Finset.univ_nonempty
    linarith
  have h2 : ∃ j, p ≤ X j := by
    by_contra h
    simp only [not_exists, not_le] at h
    have : ∑ i, x i p < 0 :=
      Finset.sum_neg (fun i _ => hneg i p (h i)) Finset.univ_nonempty
    linarith
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_⟩
  have hseg : p ∈ segment ℝ (X i) (X j) := by
    rw [segment_eq_Icc (hi.trans hj)]; exact ⟨hi, hj⟩
  exact segment_subset_convexHull (Set.mem_range_self i) (Set.mem_range_self j) hseg

/-- **Proposition 1, lineaarinen kysyntä.** Jos `x i p = aᵢ (Xᵢ - p)`, `aᵢ > 0`, ja markkina
selvitetään (`Σ x i p = 0`), hinta on painotettu keskiarvo painoin `wᵢ = aᵢ / Σ aⱼ`. -/
theorem prop1_lineaarinen [Nonempty ι] (X a : ι → ℝ) (ha : ∀ i, 0 < a i) {p : ℝ}
    (hclear : ∑ i, a i * (X i - p) = 0) :
    p = ∑ i, (a i / ∑ j, a j) * X i := by
  have hA : 0 < ∑ j, a j := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hclear
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hA.ne']
  linarith

end Teesi
