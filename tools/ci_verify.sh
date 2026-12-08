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
node tests/test_discussion_browser.cjs "$site"
# After an English-only merge the general browser tests and the waiting-page round
# trip must pass as well: a real one-sentence edit of chapter 3 or chapter 1 (whose
# Korean page other checks start from), and a terminology policy change that makes
# every chapter wait.
for edit in "--chapter 3" "--chapter 1" "--terminology"; do
    out="$work/english-only-$(echo "$edit" | tr -dc 'a-z0-9')"
    python3 tests/english_only_site.py "$out" $edit
    node tests/test_release_browser.cjs "$out"
    node tests/test_feedback_browser.cjs "$out"
    node tests/test_stale_browser.cjs "$out"
done
python3 tools/release_site.py verify "$site"
# The deploy job's first Pages step, run on this build with the same command line.
python3 tools/public_pages.py check "$site" "$(sha256sum "$site/release.json" | cut -d' ' -f1)"
