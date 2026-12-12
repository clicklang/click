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
#
# It also counts every call of a retiring route (`omt_census::count_call`),
# such as `synthesize_surface_bitvector`, by call site, and lists the route's
# written call sites, so a route's remaining callers and how often the corpus
# reaches each are one report.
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
# Route calls are counted per call site, not as conversions.
ROUTES = {"surface_bitvector"}
total = sum(count for kind, count in kinds.items() if kind not in ROUTES)
print(f"old-format conversions: {total} over {processes} processes (corpus run {elapsed}s wall)")
print("\nby kind:")
for kind, count in kinds.most_common():
    if kind not in ROUTES:
        print(f"  {count:>10}  {kind}")
print("\ntop 30 sites:")
for (kind, site), count in [item for item in sites.most_common() if item[0][0] not in ROUTES][:30]:
    print(f"  {count:>10}  {kind:<28} {site}")
for route in sorted(ROUTES):
    calls = [(site, count) for (kind, site), count in sites.most_common() if kind == route]
    print(f"\n{route} calls by call site: {sum(count for _, count in calls)} at {len(calls)} sites")
    for site, count in calls:
        print(f"  {count:>10}  {site}")
PY

# The written call sites of each retiring route, reached or not.
echo
echo "synthesize_surface_bitvector written call sites (definition and recursion included):"
git grep -n -w synthesize_surface_bitvector -- 'src/*.rs' ':!*tests.rs' ':!src/scaling_tests' \
    | awk -F: '{print "  " $1 ":" $2}'
