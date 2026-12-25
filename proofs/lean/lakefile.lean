import Lake
open Lake DSL

package fama

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

/-- Core modules (71). Standalone except LawIVBridge, which imports LawIVPriceProcess and LawIVGameLink. -/
@[default_target]
lean_lib Fama where
  srcDir := "modules"
  roots := #[
    `SingleBondBoundCore,
    `SingleBondBoundSharpCore,
    `BenchmarkMismatchBias,
    `BeyondLinearCore,
    `BiExpContract,
    `BlindSpotMinimax,
    `CoerciveEnergyBall,
    `CondCrossCov,
    `ConverseEnvelopeCore,
    `DR6RationalCore,
    `DeltaComparativeCore,
    `DgpMatchingGap,
    `DiscreteVilleThermo,
    `DuncanKailathCausal,
    `EndToEndDiscreteMarket,
    `FiniteHorizonH2,
    `FiniteHorizonZeroShift,
    `FiniteTimingSeparation,
    `FiniteTimingValue,
    `FullADichotomy,
    `FullChaosJensen,
    `G24LegendreCore,
    `GlobalPhaseBoundary,
    `H2EllipticalReversal,
    `H2GlobalMinimax,
    `HeatNonCommute,
    `HiddenEntryFrontierCore,
    `HockeyStickPhase,
    `IdentificationCore,
    `JointBudgetCore,
    `JointBudgetProcess,
    `JointFourLawsCore,
    `JumpFloorFinite,
    `KalmanGirsanovQuadBridge,
    `KernelContinuityCore,
    `LawIBundleLink,
    `LawIIIGameLink,
    `LawIIIPriceProcess,
    `LawIIJumpCore,
    `LawIVBridge,
    `LawIVCapCore,
    `LawIVGameLink,
    `LawIVPriceProcess,
    `Lemma34Measure,
    `LocalFisherDeterrence,
    `MandateSignReversal,
    `MurphyDecomposition,
    `NarrowCBand,
    `NonGaussianOrderParam,
    `NovikovTailBound,
    `OddMinimaxCeiling,
    `OuterRigidityCore,
    `PathGatedDichotomy,
    `PathGatedFinite,
    `PhiStarLowerBound,
    `PortableKernelInvariance,
    `PublicChargeCore,
    `PurePDClawback,
    `RationalPartitionG3,
    `SecondOrderPocket,
    `SeriesConsistentCancel,
    `TerminalSpliceCore,
    `TightFiniteZCore,
    `TripleCrossCov,
    `UniformScalingCore,
    `VisibleHJBCoercive,
    `SingleBondBracketCore,
    `WhittleKailathChernoff,
    `WindowCouplingCore,
    `WindowCouplingV2,
    `ZakaiTheoremCBridge]

/-- Cited standalone modules (18). Each imports only Mathlib. -/
@[default_target]
lean_lib FamaCited where
  srcDir := "cited/standalone"
  roots := #[
    `EvidenceDecayCore,
    `F11ZeroCashTrap,
    `FV1993,
    `G24SymmetricBound,
    `G25AffineDensity,
    `InvisibleRentCore,
    `Law2Six,
    `LawICore,
    `LawIIFlowBridge,
    `LawIIICeilingLimit,
    `LawIIIGeneralN,
    `LawIIIMixedLimit,
    `LawIIIMonotonicity,
    `LawIIIPoisson,
    `LawIIISPE,
    `Lemma10Star,
    `ReversalBasic,
    `SmallBondRegret]

/-- Cited multi-file modules: 8 cited targets and their 28 `Fama.*` dependencies.
The glob must cover the dependencies too: Lake resolves an import to a library through
its `globs`, so listing only the 8 targets leaves the dependencies unbuildable. -/
@[default_target]
lean_lib FamaMultifile where
  srcDir := "cited/multifile"
  globs := #[.submodules `Fama]
  roots := #[`Fama]

/-- Three cores added in edition v38.0. Each imports only Mathlib. -/
@[default_target]
lean_lib FamaV380 where
  srcDir := "v380_cores"
  roots := #[
    `GapMonotonicityCore,
    `ExcessSignCore,
    `HiddenEntryRelaxationCore]

/-- Three cores added in edition v39.0. Each imports only Mathlib. -/
@[default_target]
lean_lib FamaV390 where
  srcDir := "v390_cores"
  roots := #[
    `RoundTripCertificateCore,
    `ReversePinskerBinaryCore,
    `CubicInsiderCapCore]

/-- Two cores added in edition v40.0. Each imports only Mathlib. -/
@[default_target]
lean_lib FamaV400 where
  srcDir := "v400_cores"
  roots := #[
    `ReversePinskerSimplexCore,
    `JacobiLotCornerCore]

/-- Three cores added in edition v41.0. Each imports only Mathlib. -/
@[default_target]
lean_lib FamaV410 where
  srcDir := "v410_cores"
  roots := #[
    `JacobiNTwoCore,
    `TransitionPathCore,
    `InformationIdentity]
