#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

# Keep the entire independently verified R09 replay unchanged.
case "${1:-}" in
  "") bash replay.sh ;;
  --new-only)
    # For replay after the unchanged baseline has already been checked.
    test "$(lean --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
    (cd reference && sha256sum -c SHA256SUMS)
    (cd vendor/paperlib && sha256sum -c SHA256SUMS)
    (cd vendor/planar && sha256sum -c SHA256SUMS)
    ;;
  *) echo "usage: bash replay-r10.sh [--new-only]" >&2; exit 2 ;;
esac

lake build SingleResidueQuartic.Finite24
lake env lean -DwarningAsError=true tests/Finite24.lean
for proof_module in \
    SingleResidueQuartic.{Finite24Arithmetic,Finite24Exact,Finite24FieldTable} \
    SingleResidueQuartic.{Finite24Fiber,Finite24Bounds,Finite24Root,Finite24AlgebraChecks} \
    SingleResidueQuartic.{Finite24Disk,Finite24Windows,Finite24Jacobian} \
    SingleResidueQuartic.{Finite24Balls,Finite24BallData,Finite24Readout} \
    SingleResidueQuartic.{Finite24Crossing,Finite24Contour,Finite24}; do
  lake env leanchecker --verbose "$proof_module"
done
lake env lean -DwarningAsError=true AuditFinite24.lean | diff -u audit/r10-axioms.txt -
