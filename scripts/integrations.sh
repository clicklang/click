#!/usr/bin/env bash
# Verify the upstream integrations (`integrations/*/verify.sh`) against their
# pinned upstream source. The nightly workflow's `integrations` job runs it.
#
#   scripts/integrations.sh [PROOF...]
#
# Each PROOF is one `verify.sh` run: `cjson`, `json-c-version`,
# `json-c-array-list`, `json-c-array-index`, `json-c-array-delete-tail`,
# `json-c-array-delete-invalid`, `json-c-string-length`, `json-c-string-data`,
# `json-c-string-getter`, `json-c-printbuf`, `json-c-printbuf-new`,
# `json-c-printbuf-append`, `json-c-encode-null`,
# `json-c-encode-boolean`, `json-c-encode-string-plain`,
# `json-c-encode-string-escapes`, `json-c-object-types`,
# `json-c-object-boolean-new`, `json-c-object-boolean-set`,
# `json-c-object-refcount`, `json-c-tokener-utf8`, `json-c-tokener-accessors`,
# `json-c-tokener-reset`, or `json-c-tokener-free`.
# With none, all of them run.
# The upstream repositories are fetched at their pinned commits into
# `$CLICK_INTEGRATION_CACHE` (default `~/.cache/click/integrations`), which
# needs network access to github.com. `CLICK` selects the Click binary;
# otherwise this builds `target/release/click`. With `CLICK_NIGHTLY_REPORT_DIR`
# set, each run is recorded in `integrations.jsonl` for
# `scripts/nightly-report.py`. The exit status is 1 if any proof failed.
set -uo pipefail
export LC_ALL=C

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cache=${CLICK_INTEGRATION_CACHE:-$HOME/.cache/click/integrations}
report_dir=${CLICK_NIGHTLY_REPORT_DIR:-}

# proof  upstream checkout  upstream URL  pinned commit  verify.sh arguments
proofs=(
    "cjson|cJSON|https://github.com/DaveGamble/cJSON.git|c859b25da02955fef659d658b8f324b5cde87be3|cjson/verify.sh"
    "json-c-version|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh version"
    "json-c-array-list|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh array-list"
    "json-c-array-index|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh array-index"
    "json-c-array-delete-tail|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh array-delete-tail"
    "json-c-array-delete-invalid|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh array-delete-invalid"
    "json-c-string-length|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh string-length"
    "json-c-string-data|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh string-data"
    "json-c-string-getter|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh string-getter"
    "json-c-printbuf|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh printbuf"
    "json-c-printbuf-new|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh printbuf-new"
    "json-c-printbuf-append|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh printbuf-append"
    "json-c-encode-null|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh encode-null"
    "json-c-encode-boolean|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh encode-boolean"
    "json-c-encode-string-plain|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh encode-string-plain"
    "json-c-encode-string-escapes|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh encode-string-escapes"
    "json-c-object-types|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh object-types"
    "json-c-object-boolean-new|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh object-boolean-new"
    "json-c-object-boolean-set|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh object-boolean-set"
    "json-c-object-refcount|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh object-refcount"
    "json-c-tokener-utf8|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh tokener-utf8"
    "json-c-tokener-accessors|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh tokener-accessors"
    "json-c-tokener-reset|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh tokener-reset"
    "json-c-tokener-free|json-c|https://github.com/json-c/json-c.git|05180c1fa385eb39274cf0a17223da1b82832773|json-c/verify.sh tokener-free"
)

selected=("$@")
if (( ${#selected[@]} == 0 )); then
    for entry in "${proofs[@]}"; do
        selected+=("${entry%%|*}")
    done
fi
for name in "${selected[@]}"; do
    if ! printf '%s\n' "${proofs[@]}" | grep -q "^$name|"; then
        echo "Unknown integration proof: $name" >&2
        exit 2
    fi
done

if [[ -z ${CLICK:-} ]]; then
    cargo build --release --bin click --manifest-path "$root/Cargo.toml" || exit 1
    export CLICK=$root/target/release/click
fi

# Fetch only the pinned commit; `verify.sh` extracts it with `git archive`.
fetch() {
    local checkout=$cache/$1 url=$2 commit=$3
    if git -C "$checkout" cat-file -e "$commit^{commit}" 2>/dev/null; then
        return 0
    fi
    mkdir -p "$checkout" &&
        git -C "$checkout" init -q &&
        git -C "$checkout" fetch -q --depth 1 "$url" "$commit"
}

# Append one record in the form `src/nightly_report.rs` writes.
record() {
    [[ -n $report_dir ]] || return 0
    mkdir -p "$report_dir"
    python3 -I - "$report_dir/integrations.jsonl" "$@" <<'PY'
import json
import sys

path, name, passed, seconds, log = sys.argv[1:]
record = {"kind": "integration", "name": name, "passed": passed == "1", "seconds": float(seconds)}
if passed != "1":
    lines = open(log, errors="replace").read().splitlines()
    # Lead with what failed, then Click's own output, which follows the last
    # line of CMake's configure and build progress.
    failed = [line for line in lines if line.startswith("failed: ")]
    build = ("-- ", "[", "Built target")
    start = max((i + 1 for i, line in enumerate(lines) if line.startswith(build)), default=0)
    kept = [line for line in lines[start:] if line not in failed]
    record["message"] = "\n".join(failed + kept[:80])
with open(path, "a") as out:
    out.write(json.dumps(record) + "\n")
PY
}

status=0
log_dir=$(mktemp -d)
trap 'rm -rf -- "$log_dir"' EXIT
for name in "${selected[@]}"; do
    entry=$(printf '%s\n' "${proofs[@]}" | grep "^$name|")
    IFS='|' read -r _ checkout url commit command <<< "$entry"
    read -r script arguments <<< "$command"
    log=$log_dir/$name.log
    echo "== $name"
    start=$(date +%s)
    if fetch "$checkout" "$url" "$commit" > "$log" 2>&1 &&
        "$root/integrations/$script" "$cache/$checkout" $arguments >> "$log" 2>&1; then
        passed=1
    else
        passed=0
        status=1
    fi
    seconds=$(( $(date +%s) - start ))
    if (( passed )); then
        echo "passed in ${seconds}s"
    else
        tail -n 40 "$log"
        echo "FAILED in ${seconds}s"
    fi
    record "$name" "$passed" "$seconds" "$log"
done
exit "$status"
