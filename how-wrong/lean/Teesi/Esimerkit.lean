import Teesi.Hinta

/-!
# T3: konkreettiset suppeat populaatiot

* `nollajoukko`: jokainen arvioi `0` (joukko `S = {0}`); hinta on `0`, virhe `|v|`, kaikilla `n`.
* `yksipuolinen`: jokainen arvio on `≤ v - c`; hinta on `≤ v - c` ja virhe `≥ c`, kaikilla `n`.
* `puoliavaruus`: monen arvopaperin tapaus. Jos jokaisen sijoittajan arviovirhe `x i - v`
  osoittaa suuntaan `f` vähintään `c`:n verran (`c ≤ ⟪x i - v, f⟫`), hinnan virhe on
  vähintään `c / ‖f‖`. Tätä käytetään korrelaatiomallin kytkennässä (`Teesi.Korrelaatio`).
-/

open Finset RealInnerProductSpace

namespace Teesi

universe u
variable {ι : Type u} [Fintype ι]

/-- **T3a (nollajoukko).** Kun jokainen arvioi `0`, hinta on `0` ja virhe on `|v|` millä tahansa
lukumäärällä ja painoilla. -/
theorem nollajoukko (P : Populaatio ι ℝ) (h : ∀ i, P.arvio i = 0) (v : ℝ) :
    hinta P = 0 ∧ |hinta P - v| = |v| := by
  have := hinta_identiteetti P 0 h
  refine ⟨this, ?_⟩
  rw [this, zero_sub, abs_neg]

/-- **T3b (yksipuolinen virhe).** Jos jokainen arvio on enintään `v - c`, hinta on enintään
`v - c`, eli virhe on vähintään `c`, millä tahansa lukumäärällä ja painoilla. -/
theorem yksipuolinen (P : Populaatio ι ℝ) {v c : ℝ} (h : ∀ i, P.arvio i ≤ v - c) :
    hinta P ≤ v - c := by
  have : hinta P - (v - c) = ∑ i, P.paino i * (P.arvio i - (v - c)) := by
    simp only [hinta, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      P.paino_summa, one_mul]
  have hle : ∑ i, P.paino i * (P.arvio i - (v - c)) ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (P.paino_nonneg i) (by linarith [h i])
  linarith

theorem yksipuolinen_virhe (P : Populaatio ι ℝ) {v c : ℝ} (h : ∀ i, P.arvio i ≤ v - c) :
    c ≤ |hinta P - v| := by
  have := yksipuolinen P h
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- Sama esimerkki kattavuuslauseen kautta: `S = (-∞, v - c]`, `c > 0`, jolloin `v` ei kuulu
`S`:n konveksin verhon sulkeumaan ja T2 antaa yhteisen alarajan. -/
theorem yksipuolinen_kattavuus {v c : ℝ} (hc : 0 < c) :
    v ∉ closure (convexHull ℝ (Set.Iic (v - c))) := by
  rw [(convex_Iic (v - c)).convexHull_eq, closure_Iic]
  simp only [Set.mem_Iic, not_le]
  linarith

section Puoliavaruus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sisätulo hinnan kanssa on painotettu keskiarvo sisätuloista. -/
lemma inner_hinta_sub (P : Populaatio ι E) (v f : E) :
    ⟪hinta P - v, f⟫ = ∑ i, P.paino i * ⟪P.arvio i - v, f⟫ := by
  have hv : v = ∑ i, P.paino i • v := by
    rw [← Finset.sum_smul, P.paino_summa, one_smul]
  have : hinta P - v = ∑ i, P.paino i • (P.arvio i - v) := by
    conv_lhs => rw [hv]
    simp only [hinta, smul_sub, Finset.sum_sub_distrib]
  rw [this, sum_inner]
  simp only [real_inner_smul_left]

/-- **T3c (puoliavaruus).** Jos jokaisen arviovirhe on suunnassa `f` vähintään `c`,
hinnan virhe on suunnassa `f` vähintään `c`, ja `c ≤ ‖f‖ · ‖hinta - v‖`. -/
theorem puoliavaruus (P : Populaatio ι E) {v f : E} {c : ℝ}
    (h : ∀ i, c ≤ ⟪P.arvio i - v, f⟫) :
    c ≤ ⟪hinta P - v, f⟫ ∧ c ≤ ‖f‖ * ‖hinta P - v‖ := by
  have h1 : c ≤ ⟪hinta P - v, f⟫ := by
    rw [inner_hinta_sub]
    calc c = ∑ i, P.paino i * c := by rw [← Finset.sum_mul, P.paino_summa, one_mul]
      _ ≤ ∑ i, P.paino i * ⟪P.arvio i - v, f⟫ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.paino_nonneg i)
  refine ⟨h1, h1.trans ?_⟩
  calc ⟪hinta P - v, f⟫ ≤ |⟪hinta P - v, f⟫| := le_abs_self _
    _ ≤ ‖hinta P - v‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ = ‖f‖ * ‖hinta P - v‖ := mul_comm _ _

end Puoliavaruus

end Teesi
