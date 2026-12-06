#!/bin/sh
# The verifier exports this decision to both upload and deployment jobs.
set -eu
if [ "$GITHUB_EVENT_NAME" = push ] && [ "$GITHUB_REF" = refs/heads/main ] &&
   [ "$GITHUB_REPOSITORY_ID" = 1484306040 ] && [ "${BOOK_PUBLIC_PAGES_ENABLED:-}" = true ]; then
    echo publish=true
else
    echo publish=false
fi
