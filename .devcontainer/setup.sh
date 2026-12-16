#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_MODULE="ToyJaxBook"
BUILD_ROOT="$REPO_ROOT/verso"
MODE=legacy
if [[ "${1:-}" == --author ]]; then
  MODE=author
elif [[ -f "$REPO_ROOT/.github/book.json" ]]; then
  learner_project=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1])).get("learner_project", ""))' "$REPO_ROOT/.github/book.json")
  if [[ -n "$learner_project" ]]; then
    MODE=learner
    BUILD_ROOT="$REPO_ROOT/$learner_project"
  fi
fi
TOOLCHAIN_FILE="$BUILD_ROOT/lean-toolchain"
MODULE_ROOT="$BUILD_ROOT/$LEAN_MODULE"

if [[ ! -f "$TOOLCHAIN_FILE" ]]; then
  echo "Missing toolchain file: $TOOLCHAIN_FILE" >&2
  exit 1
fi

TOOLCHAIN="$(tr -d '[:space:]' < "$TOOLCHAIN_FILE")"
export PATH="$HOME/.elan/bin:$PATH"

if ! command -v elan >/dev/null 2>&1; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "$TOOLCHAIN" --no-modify-path
fi

for profile in "$HOME/.bashrc" "$HOME/.profile"; do
  if [[ -f "$profile" ]] && ! grep -Fq '.elan/bin' "$profile"; then
    printf '\nexport PATH="$HOME/.elan/bin:$PATH"\n' >> "$profile"
  fi
done

elan toolchain install "$TOOLCHAIN"

if [[ "$MODE" != legacy ]]; then
  cd "$BUILD_ROOT"
  lake build
  exit
fi

if [[ -d "$MODULE_ROOT" ]]; then
  targets_output="$(
    python3 - "$MODULE_ROOT" "$LEAN_MODULE" <<'PY'
import sys
from pathlib import Path

root = Path(sys.argv[1])
lean_module = sys.argv[2]
excluded = {"Translations", "Ko", "Sheets"}
targets = []
for subdir in sorted(p for p in root.iterdir() if p.is_dir() and p.name not in excluded):
    for lean_file in sorted(subdir.rglob("*.lean")):
        rel = lean_file.relative_to(root).with_suffix("")
        targets.append(lean_module + "." + ".".join(rel.parts))
for t in targets:
    print(t)
PY
  )"
  targets=()
  if [[ -n "$targets_output" ]]; then
    mapfile -t targets <<< "$targets_output"
  fi
  if (( ${#targets[@]} > 0 )); then
    (cd "$REPO_ROOT/verso" && lake build "${targets[@]}")
  fi
fi
