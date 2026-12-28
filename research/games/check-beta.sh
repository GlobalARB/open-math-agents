#!/usr/bin/env bash
# Rebuild the local research imports with the toolchain pinned by tools/oma.sh setup.
set -euo pipefail
repo=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
build="$repo/.oma/beta-research"
cd "${OMA_FC:-$repo/.oma/formal-conjectures}"
mkdir -p "$build/research/games"

lake env bash -s -- "$repo" "$build" <<'LEAN_BUILD'
set -euo pipefail
repo=$1
build=$2
export LEAN_PATH="$build:${LEAN_PATH:-}"
modules=(BetaBellman BetaCutoff BetaRegime BetaSmall BetaPolicy BetaBarrier BetaSlope BetaLimit BetaEstimate BetaWaiting BetaSecond BetaInverse BetaRate)
for module in "${modules[@]}"; do
  echo "Checking $module"
  lean -j2 -R "$repo" -o "$build/research/games/$module.olean" "$repo/research/games/$module.lean"
done
LEAN_BUILD
