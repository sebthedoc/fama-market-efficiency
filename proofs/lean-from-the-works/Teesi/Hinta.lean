import Mathlib

/-!
# Hinta populaation kattamassa alueessa (T1, T2, T4)

Sijoittajapopulaatio on äärellinen joukko arvioita `arvio i` jossakin reaalisessa
vektoriavaruudessa `E` (reaaliluvut: yksi arvopaperi; `E = ℝ^k`: monta arvopaperia;
`E = L²(Ω)`: satunnaismuuttujat) ja painot `paino i ≥ 0`, joiden summa on 1.
Hinta on painotettu keskiarvo. Jakaumaoletuksia ei ole.

Päätulokset:
* `hinta_identiteetti`, `virhe_identiteetti` (T1): identiteettipopulaation hinta on yhteinen
  arvio kaikilla `n` ja painoilla.
* `hinta_mem_convexHull` (T2a): hinta kuuluu arvioiden joukon `S` konveksiin verhoon.
* `infDist_le_virhe` (T2b, terävä muoto): virhe on vähintään arvon etäisyys verhosta.
* `kattavuuslause` (T2): jos arvo ei kuulu verhon sulkeumaan, on yksi `d > 0`, joka rajoittaa
  virhettä alhaalta kaikilla `n`, painoilla ja populaatioilla `S`:stä.
* `kattavuus_iff` (T2 + käänteinen): arvoon pääsee mielivaltaisen lähelle jollain
  populaatiolla `S`:stä täsmälleen silloin, kun arvo kuuluu verhon sulkeumaan.
* `lukumaara_ei_riita`, `ei_lukumaaratehokkuutta` (T4): kaikilla `N` on populaatio, jossa
  `n ≥ N`, painot ovat tasan `1/n`, ja hinta on vähintään `d`:n päässä arvosta.
-/

open Finset

namespace Teesi

universe u v

/-- Äärellinen sijoittajapopulaatio: arviot ja painot (painot `≥ 0`, summa `1`). -/
structure Populaatio (ι : Type u) (E : Type v) [Fintype ι] where
  arvio : ι → E
  paino : ι → ℝ
  paino_nonneg : ∀ i, 0 ≤ paino i
  paino_summa : ∑ i, paino i = 1

variable {ι : Type u} {E : Type v} [Fintype ι]

/-- Hinta = arvioiden painotettu keskiarvo. -/
def hinta [AddCommGroup E] [Module ℝ E] (P : Populaatio ι E) : E :=
  ∑ i, P.paino i • P.arvio i

/-- Populaation `ι` on epätyhjä: painojen summa on 1. -/
lemma Populaatio.nonempty [AddCommGroup E] [Module ℝ E] (P : Populaatio ι E) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.paino_summa
  simp at this

/-! ## T1: identiteettipopulaatio -/

section T1
variable [AddCommGroup E] [Module ℝ E]

/-- **T1.** Jos jokainen sijoittaja arvioi `x`, hinta on `x`, riippumatta lukumäärästä ja
painoista. -/
theorem hinta_identiteetti (P : Populaatio ι E) (x : E) (h : ∀ i, P.arvio i = x) :
    hinta P = x := by
  simp only [hinta, h, ← Finset.sum_smul, P.paino_summa, one_smul]

end T1

/-- **T1 (virhe).** Identiteettipopulaation hintavirhe on yhden sijoittajan virhe `‖x - v‖`
kaikilla `n` ja painoilla. -/
theorem virhe_identiteetti [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Populaatio ι E) (x v : E) (h : ∀ i, P.arvio i = x) :
    ‖hinta P - v‖ = ‖x - v‖ := by
  rw [hinta_identiteetti P x h]

/-! ## T2: kattavuuslause -/

section T2
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **T2a.** Jos kaikki arviot kuuluvat joukkoon `S`, hinta kuuluu `S`:n konveksiin verhoon. -/
theorem hinta_mem_convexHull (P : Populaatio ι E) {S : Set E} (h : ∀ i, P.arvio i ∈ S) :
    hinta P ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S).sum_mem (fun i _ => P.paino_nonneg i) P.paino_summa
    (fun i _ => subset_convexHull ℝ S (h i))

/-- **T2b (terävä alaraja).** Hintavirhe on vähintään arvon `v` etäisyys arvioiden joukon
konveksista verhosta. Raja ei riipu lukumäärästä eikä painoista. -/
theorem infDist_le_virhe (P : Populaatio ι E) {S : Set E} (h : ∀ i, P.arvio i ∈ S) (v : E) :
    Metric.infDist v (convexHull ℝ S) ≤ ‖hinta P - v‖ := by
  rw [← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem (hinta_mem_convexHull P h)

/-- **T2 (kattavuuslause).** Jos arvo `v` ei kuulu joukon `S` konveksin verhon sulkeumaan,
on olemassa `d > 0`, jolla `‖hinta - v‖ ≥ d` kaikilla lukumäärillä, kaikilla painoilla ja
kaikilla populaatioilla, joiden arviot ovat `S`:ssä. Lukumäärä ei vie hintaa arvoon. -/
theorem kattavuuslause {S : Set E} {v : E} (hv : v ∉ closure (convexHull ℝ S)) :
    ∃ d > 0, ∀ (κ : Type u) [Fintype κ] (P : Populaatio κ E),
      (∀ i, P.arvio i ∈ S) → d ≤ ‖hinta P - v‖ := by
  obtain ⟨d, hd, hball⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl v hv
  refine ⟨d, hd, fun κ _ P hP => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hmem : hinta P ∈ Metric.ball v d := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hlt
  exact hball hmem (subset_closure (hinta_mem_convexHull P hP))

/-- **T2, käänteinen suunta (kattavuus riittää).** Jos `v` kuuluu verhon sulkeumaan, jokin
äärellinen populaatio `S`:stä hinnoittelee mielivaltaisen lähelle `v`:tä. -/
theorem kattavuus_riittaa {S : Set E} {v : E} (hv : v ∈ closure (convexHull ℝ S)) :
    ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (P : Populaatio κ E),
      (∀ i, P.arvio i ∈ S) ∧ ‖hinta P - v‖ < ε := by
  intro ε hε
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
  obtain ⟨κ, hκ, w, z, hw0, hw1, hzS, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hp
  refine ⟨κ, hκ, ⟨z, w, hw0, hw1⟩, hzS, ?_⟩
  have : hinta ⟨z, w, hw0, hw1⟩ = p := hsum
  rw [this, ← dist_eq_norm, dist_comm]
  exact hdist

/-- **T2 karakterisaatio.** Populaatioilla, joiden arviot ovat `S`:ssä, hinnan saa mielivaltaisen
lähelle arvoa `v` täsmälleen silloin, kun `v ∈ closure (convexHull ℝ S)`.
Markkina voi hinnoitella vain populaationsa kattaman alueen sisällä. -/
theorem kattavuus_iff {S : Set E} {v : E} :
    (∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (P : Populaatio κ E),
      (∀ i, P.arvio i ∈ S) ∧ ‖hinta P - v‖ < ε) ↔ v ∈ closure (convexHull ℝ S) := by
  constructor
  · intro h
    by_contra hv
    obtain ⟨d, hd, hlow⟩ := kattavuuslause.{0} hv
    obtain ⟨κ, _, P, hP, hlt⟩ := h d hd
    exact absurd (hlow κ P hP) (not_le.mpr hlt)
  · exact kattavuus_riittaa

end T2

/-! ## T4: lukumäärä ei riitä -/

section T4
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tasapainoinen identiteettipopulaatio: `n` sijoittajaa, kaikki arvioivat `x`, painot `1/n`. -/
noncomputable def tasaPopulaatio (n : ℕ) [NeZero n] (x : E) : Populaatio (Fin n) E where
  arvio := fun _ => x
  paino := fun _ => 1 / (n : ℝ)
  paino_nonneg := fun _ => by positivity
  paino_summa := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [Finset.card_univ, Fintype.card_fin]

/-- **T4 (lukumäärä ei riitä).** Jos `S` on epätyhjä ja `v` ei kuulu `S`:n konveksin verhon
sulkeumaan, on `d > 0` siten, että kaikilla `N` löytyy populaatio, jossa
`n ≥ N` sijoittajaa, jokaisen paino on täsmälleen `1/n` (ei keskittymistä), kaikki arviot ovat
`S`:ssä, ja hinta on vähintään `d`:n päässä arvosta. -/
theorem lukumaara_ei_riita {S : Set E} {v : E} (hS : S.Nonempty)
    (hv : v ∉ closure (convexHull ℝ S)) :
    ∃ d > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ P : Populaatio (Fin n) E,
      (∀ i, P.paino i = 1 / (n : ℝ)) ∧ (∀ i, P.arvio i ∈ S) ∧ d ≤ ‖hinta P - v‖ := by
  obtain ⟨d, hd, hlow⟩ := kattavuuslause.{0} hv
  obtain ⟨x, hx⟩ := hS
  refine ⟨d, hd, fun N => ⟨N + 1, Nat.le_succ N, tasaPopulaatio (N + 1) x,
    fun _ => rfl, fun _ => hx, hlow _ _ (fun _ => hx)⟩⟩

/-- **T4, kielletty muoto.** Ominaisuus "riittävän suuri `n` ⇒ hinta `ε`:n päässä arvosta"
on epätosi ilman kattavuuspremissiä: on `ε > 0`, jolle mikään `N` ei kelpaa, vaikka painot
ovat tasan `1/n`. -/
theorem ei_lukumaaratehokkuutta {S : Set E} {v : E} (hS : S.Nonempty)
    (hv : v ∉ closure (convexHull ℝ S)) :
    ∃ ε > 0, ¬ ∃ N : ℕ, ∀ n ≥ N, ∀ P : Populaatio (Fin n) E,
      (∀ i, P.arvio i ∈ S) → ‖hinta P - v‖ < ε := by
  obtain ⟨d, hd, h⟩ := lukumaara_ei_riita hS hv
  refine ⟨d, hd, fun ⟨N, hN⟩ => ?_⟩
  obtain ⟨n, hn, P, -, hPS, hPd⟩ := h N
  exact absurd (hN n hn P hPS) (not_lt.mpr hPd)

/-- Miljardi sijoittajaa: T4 konkreettisesti, `n ≥ 10^9`. -/
theorem miljardi_sijoittajaa {S : Set E} {v : E} (hS : S.Nonempty)
    (hv : v ∉ closure (convexHull ℝ S)) :
    ∃ d > 0, ∃ n ≥ 10 ^ 9, ∃ P : Populaatio (Fin n) E,
      (∀ i, P.arvio i ∈ S) ∧ d ≤ ‖hinta P - v‖ := by
  obtain ⟨d, hd, h⟩ := lukumaara_ei_riita hS hv
  obtain ⟨n, hn, P, -, hPS, hPd⟩ := h (10 ^ 9)
  exact ⟨d, hd, n, hn, P, hPS, hPd⟩

end T4

end Teesi
