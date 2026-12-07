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

step "Korean translations"
python3 verso/translation.py

if [ "$mode" = --automation-only ]; then
    python3 -m unittest discover -s tests
    exit 0
fi

step "Learner project: build, First/Start outputs, sources and axioms"
(cd pilot && lake build)
python3 tests/lean/check_pilot.py

step "Learner submissions"
python3 tests/lean/check_submissions.py

step "Book: Verso build and learner agreement"
(cd verso && lake build)
python3 verso/check_learner.py

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
step "Public site build and checks"
python3 tools/release_site.py build "$work/site"
python3 verso/check_site.py "$work/site"
# An English-only change makes its Korean chapter stale; that site must also pass.
TOYJAX_FORCE_STALE=3 python3 verso/build_site.py --public --out "$work/stale-site"

step "Unit tests (with the public build)"
TOYJAX_TEST_SITE="$work/site" python3 -m unittest discover -s tests

step "Mutations"
python3 tests/lean/check_mutations.py

printf '\nTextbook verification passed.\n'
