#!/bin/sh
# The verifier exports this decision to both upload and deployment jobs.
set -eu
# A manual run on main republishes the same revision, for example after a variable change.
if { [ "$GITHUB_EVENT_NAME" = push ] || [ "$GITHUB_EVENT_NAME" = workflow_dispatch ]; } &&
   [ "$GITHUB_REF" = refs/heads/main ] &&
   [ "$GITHUB_REPOSITORY_ID" = 1484306040 ] && [ "${BOOK_PUBLIC_PAGES_ENABLED:-}" = true ]; then
    echo publish=true
else
    echo publish=false
fi
