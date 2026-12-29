#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-only
# Requires the Lean project and its dependencies already built.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p local-check
mapfile -t targets < targets.txt
lake env leanexport Burnside253 -- "${targets[@]}" | lake env nanoda_bin nanoda.json | tee local-check/nanoda.txt
grep -Eq '^Checked [0-9]+ declarations with no errors' local-check/nanoda.txt
