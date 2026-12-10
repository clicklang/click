#!/usr/bin/env bash
# Counts the run-time conversions to the old term format (`src/omt_census.rs`)
# over the mdtest and example corpus, and prints the total, the total per
# kind, and the top sites. It is the milestone metric for "nothing builds an
# old-format value at run time"; it is a measurement, not the gate.
#
#     scripts/omt-census.sh [REPORT_DIR] [JOBS]
#
# The harnesses run release builds with the `omt-census` feature on at most
# JOBS (default 4) CPUs, which bounds their fixture pools. Each process writes
# its counts at exit to REPORT_DIR (default: a fresh directory under target/);
# this script adds them up. Fixture verdicts do not affect the count.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

report="${1:-target/omt-census/$(date +%Y%m%dT%H%M%S)}"
jobs="${2:-4}"
rm -rf "$report"
mkdir -p "$report"
report="$(cd "$report" && pwd)"

export RUST_MIN_STACK="${RUST_MIN_STACK:-8388608}"
if ! command -v cargo-nextest >/dev/null 2>&1; then
    echo "error: cargo-nextest not found; install it with: cargo install cargo-nextest --locked" >&2
    exit 1
fi

# The C++ example needs the repository-owned exporter, as in the gate.
export CLICK_CPP_EXPORTER
CLICK_CPP_EXPORTER="$(scripts/build-cpp-exporter.sh)"

harness=(cargo nextest run --release --features omt-census --test mdtests --test examples)
"${harness[@]}" --no-run >"$report/build.log" 2>&1 || {
    echo "error: the census build failed; see $report/build.log" >&2
    exit 1
}
# The harnesses size their fixture pools by the CPUs they may run on.
cpus=()
if command -v taskset >/dev/null 2>&1; then
    cpus=(taskset -c "0-$((jobs - 1))")
fi
start=$(date +%s)
status=0
CLICK_OMT_CENSUS="$report" "${cpus[@]}" "${harness[@]}" \
    --test-threads "$jobs" --no-fail-fast >"$report/harness.log" 2>&1 || status=$?
elapsed=$(( $(date +%s) - start ))
if [[ $status -ne 0 ]]; then
    echo "note: the harnesses exited $status; the counts still cover every fixture run." >&2
    echo "full harness output: $report/harness.log" >&2
fi

python3 - "$report" "$elapsed" <<'PY'
import collections, glob, os, sys

report, elapsed = sys.argv[1], sys.argv[2]
sites = collections.Counter()
kinds = collections.Counter()
processes = 0
for path in glob.glob(os.path.join(report, "omt-*.tsv")):
    processes += 1
    with open(path) as handle:
        for line in handle:
            count, kind, site = line.rstrip("\n").split("\t")
            sites[(kind, site)] += int(count)
            kinds[kind] += int(count)
total = sum(kinds.values())
print(f"old-format conversions: {total} over {processes} processes (corpus run {elapsed}s wall)")
print("\nby kind:")
for kind, count in kinds.most_common():
    print(f"  {count:>10}  {kind}")
print("\ntop 30 sites:")
for (kind, site), count in sites.most_common(30):
    print(f"  {count:>10}  {kind:<28} {site}")
PY
