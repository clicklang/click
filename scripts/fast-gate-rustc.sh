#!/usr/bin/env bash
# Cargo applies package profile overrides to both builds of click-kernel.
# Only the library linked into the other test binaries needs optimization.
set -euo pipefail

if [[ "${CARGO_PKG_NAME:-}" == click-kernel ]]; then
    for arg in "$@"; do
        if [[ "$arg" == --test ]]; then
            # rustc uses the last -C opt-level. Keep all other profile flags.
            set -- "$@" -C opt-level=0
            break
        fi
    done
fi

if [[ -n "${CLICK_PREVIOUS_WORKSPACE_WRAPPER:-}" ]]; then
    exec "$CLICK_PREVIOUS_WORKSPACE_WRAPPER" "$@"
fi
exec "$@"
