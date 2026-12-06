#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

# Retain the entire independently verified R10 replay.
case "${1:-}" in
  "") bash replay-r10.sh ;;
  --new-only)
    # For a fresh source snapshot after the unchanged baseline replay passed.
    test "$(lean --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
    (cd reference && sha256sum -c SHA256SUMS)
    (cd vendor/paperlib && sha256sum -c SHA256SUMS)
    (cd vendor/planar && sha256sum -c SHA256SUMS)
    ;;
  *) echo "usage: bash replay-r11.sh [--new-only]" >&2; exit 2 ;;
esac

lake build SingleResidueQuartic.Finite24Return
lake env lean -DwarningAsError=true tests/Finite24Return.lean
for proof_module in \
    SingleResidueQuartic.{ComplexPicard,Finite24Angular,Finite24Flow,Finite24Comparison} \
    SingleResidueQuartic.{PositiveIntervalClock,Finite24Physical,Finite24Cycle,Finite24Return}; do
  lake env leanchecker --verbose "$proof_module"
done
lake env lean -DwarningAsError=true AuditFinite24R11.lean | diff -u audit/r11-axioms.txt -
