#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

test "$(lean --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
(cd reference && sha256sum -c SHA256SUMS)
(cd vendor/paperlib && sha256sum -c SHA256SUMS)
(cd vendor/planar && sha256sum -c SHA256SUMS)

lake build SingleResidueQuartic \
  +Mathlib.Analysis.Complex.JensenFormula \
  +Mathlib.Analysis.Real.Pi.Bounds \
  +Mathlib.Analysis.SpecialFunctions.Complex.Analytic \
  +Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv \
  +TauCeti.Analysis.Contour.Residue.Theorem
for test_file in \
    tests/MarkedResidue.lean tests/PairedOrder.lean tests/AffineBezout.lean \
    tests/ReturnDisplacement.lean tests/PolynomialReturn.lean tests/LowerMilestone.lean \
    tests/LowerMovingOval.lean tests/LowerActualCycles.lean tests/LowerCountLimit.lean \
    tests/DiagonalBound.lean; do
  lake env lean -DwarningAsError=true "$test_file"
done
for proof_module in \
    PaperLib.AlgebraicGeometry.ProjectiveSpace.JacobianCriterion \
    PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout \
    PaperLib.AlgebraicGeometry.ProjectiveSpace.IsolatedZeroJacobian \
    PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization \
    PaperLib.AlgebraicGeometry.AffineSpace.AffineBezout \
    SingleResidueQuartic.{MarkedResidue,PolynomialResidue,PairedMarking,PairedOrder,PairedCounting} \
    SingleResidueQuartic.{AffineIsolation,PairedBezout,UpperBound} \
    SingleResidueQuartic.{CompactZeroCount,ReturnDisplacement,ActualReturn} \
    SingleResidueQuartic.{AnalyticFlight,PolynomialFlight,PolynomialReturn,ReturnBound} \
    SingleResidueQuartic.{LowerPencil,LowerWeights,LowerStrip,LowerGapRoots,LowerBranch} \
    SingleResidueQuartic.{LowerCrossings,LowerReadout,LowerPhysicalDegree,LowerMilestone} \
    SingleResidueQuartic.{LowerTraceLift,LowerCleared,LowerDiskTransfer,LowerFiber} \
    SingleResidueQuartic.{LowerMovingOval,LowerRationalLift,LowerMovingWitness} \
    PlanarDynamics.{PositiveClock,SphereComponents,RadialGraph,NestTransport} \
    Probe.AngularLift \
    SingleResidueQuartic.{LowerShearedField,LowerReferenceFlight,ReturnFlightIntegral,LowerActualReturn} \
    SingleResidueQuartic.{LowerReturnResidue,ClosedFlight,LowerCycles,LowerCycleIsolation} \
    SingleResidueQuartic.{LowerFieldRational,LowerGenuineFamily,LowerQuarticCycles,LowerGrowth,LowerCountLimit} \
    SingleResidueQuartic.{PlaneCounting,DiagonalBound}; do
  lake env leanchecker --verbose "$proof_module"
done
lake env lean -DwarningAsError=true Audit.lean | diff -u audit/axioms.txt -
