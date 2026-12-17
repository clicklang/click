#!/usr/bin/env bash
# Build both library test targets with the ordinary Rust compiler.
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

if [[ "${CLICK_LOW_MEMORY:-}" == 1 ]] || small_machine; then
    # Kernel optimization keeps the standard-library proof inside its usual
    # 30-second timeout. Leave Surface unoptimized for smaller, faster
    # rebuilds. Keep test assertions and overflow checks in both crates.
    export CARGO_INCREMENTAL=0
    export CARGO_PROFILE_TEST_OPT_LEVEL=0
    export CARGO_PROFILE_TEST_LTO=off
    export CARGO_PROFILE_TEST_CODEGEN_UNITS=128
    kernel_profile=(--config profile.test.package.click-kernel.opt-level=1)

    # Compile the kernel dependency and then the Surface test executable.
    # Nextest reuses them and builds the kernel test executable separately.
    # Two compiler workers can share a crate but the large builds cannot
    # overlap. Leave test execution in check.sh at its usual concurrency.
    if [[ "${CARGO_BUILD_JOBS:-}" != 1 ]]; then export CARGO_BUILD_JOBS=2; fi
    cargo test -p clicklang "${targets[@]}" "${kernel_profile[@]}" --no-run >&2
    command+=("${kernel_profile[@]}")
fi

exec cargo nextest "${command[@]}"
