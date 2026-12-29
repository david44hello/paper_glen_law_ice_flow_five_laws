#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Building GlenStokesIceLaw ==="
lake build GlenStokesIceLaw

echo "=== 2. Checking PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "=== 3. Checking for sorry / admit / native_decide / custom axioms ==="
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|debug\.skipKernelTC|csimp)\b' GlenStokesIceLaw/ RegistrySolution.lean PrintAxioms.lean; then
  echo "FAIL: found banned token"
  exit 1
fi
if grep -rnE '^\s*(private |protected |noncomputable )?axiom\b' GlenStokesIceLaw/ RegistryChallenge.lean RegistrySolution.lean PrintAxioms.lean; then
  echo "FAIL: found custom axiom declaration"
  exit 1
fi

echo "ALL CHECKS PASSED"
