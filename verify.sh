#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-only
# Rebuild the imported Lean modules and check the declarations independently of the archived logs.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--offline) ;;
  *) echo 'Usage: bash verify.sh [--offline]' >&2; exit 2;;
esac
mkdir -p local-check
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
if [[ "${1:-}" != '--offline' ]]; then
  mapfile -t inputs < mathlib-imports.txt
  lake exe cache get "${inputs[@]}"
fi
lake env lean --version | tee local-check/toolchain.txt
lake build Burnside253 >local-check/build.log 2>&1 || {
  tail -n 60 local-check/build.log
  exit 1
}
tail -n 1 local-check/build.log
lake env lean CheckResult.lean | tee local-check/statement.txt
lake env lean Independent.lean | tee local-check/independence.txt
test "$(grep -c '^Checked Burnside253.Binary' local-check/independence.txt)" = 4
lake env lean Audit.lean | tee local-check/audit.txt
grep -Fxq 'Audit complete.' local-check/audit.txt
lake env lean --run Replay.lean | tee local-check/kernel.txt
grep -Fxq 'Kernel replay completed.' local-check/kernel.txt
echo 'Lean build, type checks, dependency checks, axiom audit and replay passed.'
