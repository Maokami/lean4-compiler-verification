#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_MODULE="ToyJaxBook"

LEARNER_PROJECT='pilot'
BUILD_SUBDIRS=()
BUILD_ROOT="$REPO_ROOT/verso"
MODE=legacy
if [[ "${1:-}" == --author ]]; then
  MODE=author
elif [[ -n "$LEARNER_PROJECT" ]]; then
  MODE=learner
  BUILD_ROOT="$REPO_ROOT/$LEARNER_PROJECT"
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

collect_legacy_targets() {
  local LC_ALL=C
  local subdir lean_file relative
  local selected_dirs=()
  shopt -s dotglob globstar nullglob
  if (( ${#BUILD_SUBDIRS[@]} > 0 )); then
    for relative in "${BUILD_SUBDIRS[@]}"; do
      if [[ -d "$MODULE_ROOT/$relative" ]]; then
        selected_dirs+=("$MODULE_ROOT/$relative")
      fi
    done
  else
    for subdir in "$MODULE_ROOT"/*/; do
      subdir="${subdir%/}"
      case "${subdir##*/}" in
        Translations|Ko|Sheets|Diagrams) continue ;;
      esac
      selected_dirs+=("$subdir")
    done
  fi
  for subdir in "${selected_dirs[@]}"; do
    for lean_file in "$subdir"/**/*.lean; do
      relative="${lean_file#"$MODULE_ROOT"/}"
      relative="${relative%.lean}"
      targets+=("$LEAN_MODULE.${relative//\//.}")
    done
  done
}

if [[ -d "$MODULE_ROOT" ]]; then
  targets=()
  collect_legacy_targets
  if (( ${#targets[@]} > 0 )); then
    (cd "$BUILD_ROOT" && lake build "${targets[@]}")
  fi
fi
