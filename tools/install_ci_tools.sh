#!/bin/sh
# Tools for tools/ci_verify.sh: the browser and workflow test packages in DIR and,
# when GH_TOKEN is set, the pinned gh-aw compiler for the lock check.
set -eu
dir=${1:?usage: tools/install_ci_tools.sh DIR}
npm install --prefix "$dir" --no-save --no-audit --no-fund --ignore-scripts \
    playwright@1.65.2 yaml@2.8.2 @actions/expressions@0.3.62
if [ -n "${GH_TOKEN:-}" ]; then
    gh extension install github/gh-aw --pin v1.2.2
fi
