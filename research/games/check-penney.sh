#!/usr/bin/env bash
# Rebuild the local research imports with the toolchain pinned by tools/oma.sh setup.
set -euo pipefail
repo=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
build="$repo/.oma/penney-research"
cd "${OMA_FC:-$repo/.oma/formal-conjectures}"
mkdir -p "$build/research/games"

lake env bash -s -- "$repo" "$build" <<'LEAN_BUILD'
set -euo pipefail
repo=$1
build=$2
export LEAN_PATH="$build:${LEAN_PATH:-}"
modules=(
  PenneyBias PenneySingleBorder PenneySingleBorderProbability PenneySingleBorderFamily
  PenneyBalancedBoundary PenneyBoundaryFibers PenneyBoundaryLaw PenneyBoundaryMatch
  PenneyFixedBoundary PenneyMarkerCount PenneyMarkerEdges PenneySingleBorderEdges
  PenneyWindowFinite PenneyFamilyTail PenneyLimit PenneyTailEstimate PenneyFamilyDensity
)
for module in "${modules[@]}"; do
  echo "Checking $module"
  lean -R "$repo" -o "$build/research/games/$module.olean" "$repo/research/games/$module.lean"
done
LEAN_BUILD
