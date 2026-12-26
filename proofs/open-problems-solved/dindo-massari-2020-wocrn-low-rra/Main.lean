import MainCore
import Bridge
import Certificate

/-!
# Final Zero-Hypothesis Assembly: Dindo–Massari (2020) Theorem 2 (`γ = 1/100`) Counterexample

Wires together:
- `MainCore.fullResult_of_cert_and_bound` (with `ExistenceHyp` discharged via
  `exists_fairCoinMeasure` and `Existence.exists_consensus_equilibrium`),
- `Certificate.DindoMassari2020Cert.proposition_3` (proved with kernel `decide`,
  zero `sorry`, zero `native_decide`, standard axioms only),
- `Bridge.equilibriumBound_proved` (proved with zero `sorry`, zero `native_decide`,
  standard axioms only),

into the single zero-hypothesis theorem:
```lean
theorem dindoMassari_2020_full_result : FullResultStatement
```

The concrete nonvacuous economy instance `ceEconomy (1 / 100000)` satisfies all
hypotheses A1–A5 (including BIP and A3(ii)) and admits a consensus equilibrium
(`ceEconomy_example_nonvacuous`).
-/

namespace DindoMassariLowRRA

private lemma Hcorr_eq_cert_H (z : ℝ) : Hcorr z = DindoMassari2020Cert.H z := by
  unfold Hcorr DindoMassari2020Cert.H
  split_ifs with h1 h2
  · have hmin : min 0 (z - 2 / 25) = 0 := min_eq_left (by linarith)
    rw [hmin, max_eq_right (by norm_num)]
    norm_num
  · have hmin : min 0 (z - 2 / 25) = z - 2 / 25 := min_eq_right (by linarith)
    have hmax : max (-2 / 25) (z - 2 / 25) = z - 2 / 25 := max_eq_right (by linarith)
    rw [hmin, hmax]
    ring
  · have hmin : min 0 (z - 2 / 25) = z - 2 / 25 := min_eq_right (by linarith)
    have hmax : max (-2 / 25) (z - 2 / 25) = -2 / 25 := max_eq_left (by linarith)
    rw [hmin, hmax]
    ring

private lemma psiM_eq_cert_Psi (z v abar r : ℝ) :
    PsiM 100 abar ![v, 1, abar * Real.exp (100 * z)] r =
      DindoMassari2020Cert.Psi z v abar r := by
  unfold PsiM DindoMassari2020Cert.Psi p1U p2U DindoMassari2020Cert.p1 DindoMassari2020Cert.p2
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- `CertificateHyp` discharged directly by `DindoMassari2020Cert.proposition_3`. -/
theorem certificate_proved : CertificateHyp := by
  intro abar z v r ha0 ha1 hv0 hv1 hr_lo hr_hi hPsi
  rw [psiM_eq_cert_Psi] at hPsi
  have hcert := DindoMassari2020Cert.proposition_3 z v abar r hv0 hv1 ha0 ha1 hr_lo hr_hi hPsi
  simpa only [DindoMassari2020Cert.J, DindoMassari2020Cert.g, DindoMassari2020Cert.p2,
    gFactor, p2U, Hcorr_eq_cert_H, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc,
    add_comm, add_left_comm, add_assoc] using hcert

/-- **Zero-hypothesis final theorem:** Dindo–Massari (2020) Theorem 2 fails for CRRA `γ = 1/100`.
    All hypotheses (including A1–A5, BIP, A3(ii), fair coin measure, equilibrium existence,
    Proposition 3 certificate, and the equilibrium-to-supermartingale bridge) are proved. -/
theorem dindoMassari_2020_full_result : FullResultStatement :=
  fullResult_of_cert_and_bound certificate_proved equilibriumBound_proved

/-- Concrete nonvacuous instance: `ceEconomy (1 / 100000)` satisfies all economy hypotheses
    (including BIP and A3(ii)) and admits at least one consensus equilibrium. -/
theorem ceEconomy_example_nonvacuous :
    (0 < (1 / 100000 : ℝ) ∧ (1 / 100000 : ℝ) ≤ 8 / 100000) ∧
    (∃ c q r, IsConsensusEquilibrium (ceEconomy (1 / 100000)) c q r) :=
  ⟨⟨by norm_num, by norm_num⟩, exists_consensus_equilibrium (1 / 100000) (by norm_num) (by norm_num)⟩

end DindoMassariLowRRA

#print axioms DindoMassariLowRRA.dindoMassari_2020_full_result
#print axioms DindoMassariLowRRA.ceEconomy_example_nonvacuous
