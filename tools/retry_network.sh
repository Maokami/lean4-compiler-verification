#!/bin/sh
# Run a command again, with exponential backoff, only when it failed on the network.
#
#   sh tools/retry_network.sh COMMAND [ARGS...]
#
# The command's output is shown as it runs. When it fails and the output carries one
# of the connection errors below (git, curl, elan), the command runs again after
# RETRY_DELAY seconds (default 15), doubling each time, up to RETRY_ATTEMPTS runs in
# all (default 3). Any other failure, such as a build or check error or a missing URL,
# ends the script at once with the command's own exit status. RETRY_CLEANUP, when set,
# is a shell command run before each retry (to drop a half-fetched package, for example).
set -u
attempts=${RETRY_ATTEMPTS:-3}
delay=${RETRY_DELAY:-15}
[ "$#" -gt 0 ] || { echo "usage: sh tools/retry_network.sh COMMAND [ARGS...]" >&2; exit 2; }

# Connection failures seen on hosted runners (runs 50376195228 and 50427022958) and
# their usual neighbours. A build or check error never prints these.
network='unable to access '"'"'https://|Could not resolve host|Failed to connect to|SSL connection timeout'
network=$network'|Connection timed out|Operation timed out|Timeout was reached|Connection reset by peer'
network=$network'|The remote end hung up unexpectedly|early EOF|RPC failed|gnutls_handshake\(\) failed'
network=$network'|TLS connection was non-properly terminated|curl: \((6|7|18|28|35|52|56)\)'
network=$network'|returned error: 5[0-9][0-9]|error during download|unsuccessful status code: 5[0-9][0-9]'
# A bad, unauthorized, forbidden, missing or gone URL (git and curl print "returned error:
# 404", elan "unsuccessful status code: 404") stays so, and git also prints "unable to
# access" for it: such a failure is not retried even when it matches the list above.
permanent='(returned error|unsuccessful status code): (40[0-4]|410)'

work=$(mktemp -d) || exit
trap 'rm -rf "$work"' EXIT
run=1
while :; do
    # Keep the exit status of the command, not of tee.
    { "$@" 2>&1; echo $? > "$work/status"; } | tee "$work/output"
    status=$(cat "$work/status")
    [ "$status" -eq 0 ] && exit 0
    if ! grep -Eq "$network" "$work/output" || grep -Eq "$permanent" "$work/output"; then
        exit "$status"
    fi
    if [ "$run" -ge "$attempts" ]; then
        echo "retry_network: still failing on the network after $run attempts: $*" >&2
        exit "$status"
    fi
    echo "retry_network: network failure (exit $status), attempt $run of $attempts; retrying in ${delay}s: $*" >&2
    sleep "$delay"
    if [ -n "${RETRY_CLEANUP:-}" ]; then
        sh -c "$RETRY_CLEANUP" || exit
    fi
    run=$((run + 1))
    delay=$((delay * 2))
done
