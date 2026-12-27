#!/bin/bash
# Checks the proof in a clean copy of this folder: comparator (Solution.lean proves exactly the statements of
# Challenge.lean, with only the permitted axioms), every kernel that comes with Lean 4.37.0, and the list of axioms.
# No network, no Mathlib; one to two minutes.
#
# Usage: bash check.sh [--no-sandbox]
# The comparator comes first, so that nothing is built outside its sandbox before it has judged the proof. The sandbox
# needs bubblewrap (`bwrap`); --no-sandbox leaves it out: only for code you trust.
set -euo pipefail
cd "$(dirname "$0")"
FLAGS=(--config comparator.json --paranoid)
if [ "${1:-}" = "--no-sandbox" ]; then FLAGS+=(--inadvisably-no-sandbox); fi
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT
cp -r BlockWords ./*.lean comparator.json lake-manifest.json lakefile.toml lean-toolchain "$WORK"
cd "$WORK"
lake comparator "${FLAGS[@]}"
lake env lean Axioms.lean
echo "check.sh: all checks passed"
