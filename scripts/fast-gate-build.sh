#!/usr/bin/env bash
# Build the workspace library test targets with the ordinary Rust compiler.
# Output is nextest's reusable binary metadata, or a CI archive when requested.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# A container may see the host's physical RAM in /proc/meminfo. Also check
# its cgroup limit. Keep the usual parallel incremental builds on larger hosts.
small_machine() {
    local file limit
    for file in /sys/fs/cgroup/memory.max /sys/fs/cgroup/memory/memory.limit_in_bytes; do
        [[ -r "$file" ]] || continue
        read -r limit < "$file"
        if [[ "$limit" =~ ^[0-9]+$ ]] && (( limit <= 8 * 1024**3 )); then
            return 0
        fi
    done
    [[ -r /proc/meminfo ]] &&
        awk '$1 == "MemTotal:" { small = ($2 <= 8 * 1024 * 1024) } END { exit !small }' /proc/meminfo
}

targets=(--lib --features fast-gate)
if [[ "${1:-}" == --archive && "$#" == 2 ]]; then
    command=(archive --workspace "${targets[@]}" --archive-file "${2:?archive path required}")
elif [[ "$#" == 0 ]]; then
    command=(list --workspace "${targets[@]}" --list-type binaries-only --message-format json)
else
    echo "usage: scripts/fast-gate-build.sh [--archive PATH]" >&2
    exit 2
fi

# The standard-library proof needs an optimized kernel to stay within its
# 30-second timeout on CI as well as smaller hosts. Avoid the extra cost of
# ThinLTO and keep the usual test assertions and overflow checks.
kernel_profile=(--config profile.test.package.click-kernel.opt-level=1)
export CARGO_PROFILE_TEST_LTO=off

# Use the same wrapper in both stages and in CI. Cargo includes the workspace
# wrapper in artifact hashes, keeping these builds separate from cargo test.
export CLICK_PREVIOUS_WORKSPACE_WRAPPER="${RUSTC_WORKSPACE_WRAPPER:-}"
export RUSTC_WORKSPACE_WRAPPER="$PWD/scripts/fast-gate-rustc.sh"

if [[ "${CLICK_LOW_MEMORY:-}" == 1 ]] || small_machine; then
    export CARGO_INCREMENTAL=0
    export CARGO_PROFILE_TEST_OPT_LEVEL=0
    export CARGO_PROFILE_TEST_CODEGEN_UNITS=128

    # Keep two workers for the dependencies and facade. The verifier tests
    # enable program fixtures, so prebuild that same feature set here.
    if [[ "${CARGO_BUILD_JOBS:-}" != 1 ]]; then export CARGO_BUILD_JOBS=2; fi
    cargo test -p clicklang "${targets[@]}" --features click-program/test-support \
        "${kernel_profile[@]}" --no-run >&2

    # Compile the three remaining test binaries one at a time. This applies
    # only to the build, leaving nextest's test execution concurrency intact.
    export CARGO_BUILD_JOBS=1
fi

exec cargo nextest "${command[@]}" "${kernel_profile[@]}"
