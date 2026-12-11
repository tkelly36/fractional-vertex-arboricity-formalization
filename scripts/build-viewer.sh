#!/usr/bin/env bash
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
trellis_source="${1:?Pass the path to the Trellis source checkout recorded in README.md}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" LAKE_JOBS="${LAKE_JOBS:-1}"
python3 "$trellis_source/scripts/build_public_tablet_viewer.py" "$repo" "$repo/docs" \
  --title "Fractional vertex-arboricity of planar graphs" \
  --github-base "https://github.com/tkelly36/fractional-vertex-arboricity-formalization/blob/master" \
  --semantic state --no-cache-get --no-tar --cpu ""
printf '' > "$repo/docs/.nojekyll"
