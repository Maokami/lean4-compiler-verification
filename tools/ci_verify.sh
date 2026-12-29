#!/bin/sh
# The whole "Textbook verification" check. book.yml runs it for pull requests and
# main, and reader-feedback-followup.yml runs it for bot pull requests, so the
# status of that name always means the same checks.
# Usage: CI_TOOLS=<dir from tools/install_ci_tools.sh> sh tools/ci_verify.sh SITE
# TOYJAX_PUBLIC and READER_INTAKE_* select the public build as in book.yml.
set -eu
site=${1:?usage: tools/ci_verify.sh SITE}
tools=${CI_TOOLS:?set CI_TOOLS to the directory of tools/install_ci_tools.sh}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

echo "== Pages and PR follow-up workflow conditions"
cp tests/test_pages_workflow.mjs tests/test_pr_activity_workflow.mjs "$tools/"
node --test "$tools/test_pages_workflow.mjs" "$tools/test_pr_activity_workflow.mjs"

echo "== Repository checks"
sh tools/verify.sh

echo "== Public directory"
TOYJAX_PUBLIC=1 python3 tools/release_site.py build "$site"
python3 -m zipfile -e "$site/practice.zip" "$work/public-practice"
(cd "$work/public-practice/pilot" && lake build)

echo "== Browser"
export NODE_PATH="$tools/node_modules"
node tests/test_release_browser.cjs "$site"
node tests/test_feedback_browser.cjs "$site"
node tests/test_vnext_ui_browser.cjs "$site"
for edit in "--chapter 3" "--chapter 1" "--terminology"; do
    out="$work/english-only-$(echo "$edit" | tr -dc 'a-z0-9')"
    python3 tests/english_only_site.py "$out" $edit
    node tests/test_release_browser.cjs "$out"
    node tests/test_feedback_browser.cjs "$out"
    node tests/test_stale_browser.cjs "$out"
done
python3 tools/release_site.py verify "$site"
python3 tools/public_pages.py check "$site" "$(sha256sum "$site/release.json" | cut -d' ' -f1)"
