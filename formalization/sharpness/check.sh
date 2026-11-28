#!/usr/bin/env bash
set -euo pipefail
project=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd "$project"
[[ $(lean --version) == *'version 4.19.0'* ]] || { echo 'Lean 4.19.0 required' >&2; exit 1; }
if [[ ${1:-} == --fetch-cache ]]; then
  mapfile -t imports < mathlib-imports.txt
  lake exe cache get "${imports[@]}"
elif [[ $# != 0 ]]; then
  echo 'Usage: bash check.sh [--fetch-cache]' >&2; exit 2
fi
lake env bash -c 'test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b '
output=$(mktemp -d)
trap 'rm -rf "$output"' EXIT
lake env bash -c '
  set -euo pipefail
  output=$1; project=$2; shift 2
  export LEAN_PATH="$output${LEAN_PATH:+:$LEAN_PATH}"
  for module in "$@"; do
    echo "=== $module ==="
    lean --trust=0 --root="$project" -o "$output/$module.olean" "$project/$module.lean"
  done
' bash "$output" "$project" Sharpness CTMC CodimPlane CodimAlgebra CodimWords CodimCTMC
