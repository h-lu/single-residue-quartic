#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

# Additive replay only. R11's main theorem and fixed degree-24 certificate
# are independently accepted at the verified parent. Do not rerun them.
test "$(lean --githash)" = 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
(cd reference && sha256sum -c SHA256SUMS)
(cd vendor/paperlib && sha256sum -c SHA256SUMS)
(cd vendor/planar && sha256sum -c SHA256SUMS)

# Verify the actually used package checkouts. No update or network access.
python3 - <<'PY'
from pathlib import Path
import json
import re
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    root = Path(".lake/packages") / package["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(root), *args], text=True).strip()
    assert git("rev-parse", "HEAD") == package["rev"], root
    assert not git("status", "--porcelain", "--untracked-files=no"), root
    print(f'{package["name"]}: {package["rev"]} (tracked sources clean)')

sources = sorted(Path(".").glob("*.lean"))
for directory in ("SingleResidueQuartic", "tests", "vendor"):
    sources.extend(sorted(Path(directory).rglob("*.lean")))
forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b")
for source in sources:
    for number, line in enumerate(source.read_text().splitlines(), 1):
        assert not forbidden.search(line), f"{source}:{number}: {line}"
print(f"Trust-token scan passed on {len(sources)} Lean sources.")
PY

lake build SingleResidueQuartic.LowerPolynomialOval SingleResidueQuartic.UpperSignChanges
for test_file in tests/LowerPolynomialOval.lean tests/UpperSignChanges.lean; do
  echo "checking $test_file"
  lake env lean -DwarningAsError=true "$test_file"
done
for proof_module in SingleResidueQuartic.{LowerPolynomialTrace,LowerPolynomialOval,UpperSignChanges}; do
  lake env leanchecker --verbose "$proof_module"
done
lake env lean -DwarningAsError=true AuditR12.lean | diff -u audit/r12-axioms.txt -
echo "R12: both regressions, three module kernel replays and exact axiom-record comparison passed."
