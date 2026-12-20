#!/bin/sh
# Verify the textbook: the one command for local checks and for the
# "Textbook verification" CI job.
#
#   sh tools/verify.sh                    everything below
#   sh tools/verify.sh --automation-only  Python and Node checks only, no Lean build
#
# Needs elan (Lean is pinned in pilot/ and verso/), Python 3 and Node >= 22.13.
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

mode=${1:-}
case "$mode" in
    ''|--automation-only) ;;
    *) echo "usage: sh tools/verify.sh [--automation-only]" >&2; exit 2 ;;
esac

step() { printf '\n== %s\n' "$*"; }

step "Template drift"
python3 .github/check_template_drift.py --strict

step "Python and Node checks"
python3 -m unittest discover -s verso/tests
for script in verso/static/*.js; do node --check "$script"; done

step "gh-aw workflow locks"
# Recompile every gh-aw Markdown workflow with the pinned compiler and compare the locks.
if gh aw version >/dev/null 2>&1; then
    python3 scripts/check_workflow_locks.py
elif [ -n "${CI:-}" ]; then
    echo "gh-aw v1.2.2 is required in CI (tools/install_ci_tools.sh)" >&2
    exit 1
else
    echo "Skipped locally: gh-aw is not installed (gh extension install github/gh-aw --pin v1.2.2)."
fi

step "Korean translations"
python3 verso/translation.py

step "Numbers recomputed from the Korean chapters"
python3 tests/chapter_numbers.py

if [ "$mode" = --automation-only ]; then
    python3 -m unittest discover -s tests
    exit 0
fi

step "Learner project: build, Core outputs, sources and axioms"
(cd pilot && lake build)
python3 tests/lean/check_pilot.py

step "Learner submissions"
python3 tests/lean/check_submissions.py

step "Workbook starters for the official Playground"
python3 tests/lean/check_workbooks.py

step "Book: Verso build and learner agreement"
(cd verso && lake build && lake build ToyJaxBook.Core.Ch00 ToyJaxBook.Core.Ch01 ToyJaxBook.Core.Ch02 ToyJaxBook.Core.Ch03 ToyJaxBook.Core.Ch04 ToyJaxBook.Core.Ch05 ToyJaxBook.Core.Ch06 ToyJaxBook.Core.Ch07 ToyJaxBook.Core.Ch08 ToyJaxBook.Core.Ch09 ToyJaxBook.Core.Ch10)
python3 verso/check_learner.py

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
step "Public site build and checks"
python3 tools/release_site.py build "$work/site"
python3 verso/check_site.py "$work/site"
# After an English-only merge the Korean chapter waits for its translation; the
# general checks must accept that site too, or no translation proposal could follow.
# Chapter 3 (a middle chapter), chapter 1 (whose Korean page other checks start from) and a
# terminology policy change that makes every chapter wait, the last current one included.
python3 tests/english_only_site.py "$work/english-only-site"
python3 tests/english_only_site.py "$work/english-only-site-1" --chapter 1
python3 tests/english_only_site.py "$work/english-only-site-all" --terminology

step "Unit tests (with the public build)"
TOYJAX_TEST_SITE="$work/site" python3 -m unittest discover -s tests
for edited in english-only-site english-only-site-1 english-only-site-all; do
    TOYJAX_TEST_SITE="$work/$edited" python3 -m unittest discover -s tests -p test_release_site.py
done

step "Mutations"
python3 tests/lean/check_mutations.py

printf '\nTextbook verification passed.\n'
