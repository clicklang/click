#!/usr/bin/env bash
# The budgeted gate: all library test targets, with production/CLI
# coverage and slow audits in --nightly. Local checks and CI use this script.
#
# Judge pass/fail from this script's exit status, never from piped `cargo test`
# output. A shell pipeline reports its *last* command's status, so
# `cargo test | tail` exits 0 on a failing suite. `pipefail` below makes that
# mistake impossible inside this script.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Documentation-only changes have a focused gate. Keep this opt-in so the
# ordinary invocation remains the complete green-tree verdict.
if [[ "${1:-}" == "--docs-only" ]]; then
    shift
    exec scripts/check-docs.sh "$@"
fi

run_quality_checks() {
    cargo fmt --all --check
    # `cargo fmt` follows `mod` declarations but not `include!`, and each
    # module's scaling tests are included from `src/scaling_tests/`
    # (`docs/internals/testing.md`, "Scaling tests").
    find src/scaling_tests -name '*.rs' -print0 | xargs -0 rustfmt --edition 2024 --check
    scripts/test-setup-environment.sh
    python3 -I scripts/test-check-nightly.py
    python3 -I scripts/test-benchmark-verify.py
    python3 -I scripts/test-nightly-report.py
    scripts/mdbook-build.sh
}

# CI runs formatting and documentation alongside compilation. The final
# required check requires both this stage and every test shard to pass.
if [[ "${1:-}" == "--ci-quality" ]]; then
    run_quality_checks
    exit 0
fi

# The gate has a ten-minute budget, locally and in CI
# (`docs/internals/testing.md`). A test that takes half a second or more is
# `#[ignore = "nightly: ..."]` with `#[cfg(not(feature = "fast-gate"))]` in
# shared targets. An example that does is in `NIGHTLY` in
# `tests/examples.rs`, and `click audit` runs in the import tests only under
# `CLICK_NIGHTLY`. `--nightly` runs all of it with no budget.
#
# The two fixture harnesses are single tests that each verify a whole corpus
# on every core, so they run one at a time. Every other test, including the
# ordinary tests beside `example_projects` in the examples binary, runs with
# the unit tests, in parallel: the fixture run's `--no-capture` would run
# them one at a time.
fixture_targets=(--test mdtests --test examples)
fixture_filter='binary(mdtests) | (binary(examples) & test(=example_projects))'
unit_targets=(
    --workspace --lib --bin click --test documentation --test search_boundary --test condition_transport_api --test version_manager
    --test compiler_import --test cpp_import --test rust_import
    --test bitcoin_core_money_range --test libcxx_span --test libcxx_functional
    --test examples
)
unit_filter='not (binary(examples) & test(=example_projects))'

if [[ "${1:-}" == "--ci-shard" ]]; then
    artifacts="${2:?usage: scripts/check.sh --ci-shard ARTIFACTS SUITE [SHARD/TOTAL]}"
    suite="${3:?usage: scripts/check.sh --ci-shard ARTIFACTS SUITE [SHARD/TOTAL]}"
    partition="${4:-1/1}"
    nextest_args=()
    needs_charon=""
    case "$suite" in
        unit)
            filter='not (test(gate_tests::mdtests::) | test(gate_tests::rust_import::) | test(=gate_tests::examples::example_projects))'
            nextest_args=(--partition "hash:$partition")
            ;;
        rust)
            # The only tests that run Charon, and so the only shards that
            # download the pinned compiler runtime and the Charon binaries.
            filter='test(gate_tests::rust_import::)'
            nextest_args=(--partition "hash:$partition")
            needs_charon=1
            ;;
        mdtests)
            filter='test(gate_tests::mdtests::)'
            nextest_args=(--no-capture)
            export MDTEST_PARTITION="$partition"
            ;;
        examples)
            # The example-project harness takes one cost-balanced shard of
            # the examples by `EXAMPLE_PARTITION`; the binary's other tests
            # run in the unit shards.
            filter='test(=gate_tests::examples::example_projects)'
            nextest_args=(--no-capture)
            export EXAMPLE_PARTITION="$partition"
            ;;
        nightly)
            echo "error: production nightly requires scripts/check.sh --nightly, not a fast-gate archive" >&2
            exit 2
            ;;
        *) echo "error: CI suite must be unit, rust, mdtests, or examples" >&2; exit 2 ;;
    esac

    # A few expansion regressions recurse deeply enough to overflow the
    # default per-test thread stack on otherwise healthy runners.
    export RUST_MIN_STACK="${RUST_MIN_STACK:-8388608}"

    # All consumers reuse the exporter and Rust binaries from the build job.
    # Keep the exporter in a tar file because Actions artifacts do not retain
    # executable permissions on individual uploaded files.
    mkdir -p target/cpp-exporter
    tar -xf "$artifacts/exporter.tar" -C target/cpp-exporter
    export CLICK_CPP_EXPORTER
    CLICK_CPP_EXPORTER="$PWD/target/cpp-exporter/click-cpp-exporter"
    if [[ ! -x "$CLICK_CPP_EXPORTER" ]]; then
        echo "error: shared C++ exporter is missing at $CLICK_CPP_EXPORTER" >&2
        exit 1
    fi
    # Charon and its compiler runtime are a separate artifact under `rust/`,
    # fetched only by the shards whose tests start the Rust compiler.
    if [[ -n "$needs_charon" ]]; then
        mkdir -p target/charon/debug
        tar -xzf "$artifacts/rust/charon.tar.gz" -C target/charon/debug
        export CLICK_CHARON="$PWD/target/charon/debug/charon"
        if [[ ! -x "$CLICK_CHARON" ]]; then
            echo "error: shared Charon extractor is missing at $CLICK_CHARON" >&2
            exit 1
        fi
    fi

    # Extract at the checkout root so embedded fixture paths still work on
    # GitHub's identical build/test checkout paths. No Cargo build is needed;
    # unit runners provision rustc for the search-boundary visibility probes.
    cargo-nextest nextest run --archive-file "$artifacts/tests.tar.zst" \
        --extract-to "$PWD" --extract-overwrite \
        --filterset "$filter" "${nextest_args[@]}"
    exit 0
fi

# The live Charon re-extraction alone, for work on the Rust importer. It is
# part of `--nightly`, not of the budgeted gate.
if [[ "${1:-}" == "--charon-live" ]]; then
    export RUST_MIN_STACK="${RUST_MIN_STACK:-8388608}"
    export CLICK_CHARON="${CLICK_CHARON:-$PWD/target/charon/debug/charon}"
    scripts/build-charon.sh
    cargo nextest run --test rust_import --filterset 'test(charon_)' \
        --run-ignored only --test-threads 2 --no-fail-fast --profile nightly
    exit 0
fi

# The whole-repository audits (`scripts/audit.sh`, `click audit`): expansion
# (every smart tactic expands to a proof that verifies), raise-lower (every
# fact and goal round-trips through Surface) and fact-stability (lowering
# does not depend on facts), over the examples and mdtests. Each is a job of
# the nightly workflow, not part of the budgeted gate. `--audit` alone runs
# all three; `--audit <audit>` runs one.
if [[ "${1:-}" == "--audit" ]]; then
    audit="${2:-}"
    # The expansion audit continues past a failure and paces its run.
    expansion_options=(--keep-going --time-limit 180m)
    case "$audit" in
        "" | expansion) exec scripts/audit.sh $audit . "${expansion_options[@]}" ;;
        raise-lower | fact-stability) exec scripts/audit.sh "$audit" . ;;
        *)
            echo "error: unknown audit \`$audit\`; expected expansion, raise-lower or fact-stability" >&2
            exit 2
            ;;
    esac
fi

gate_started=$SECONDS
nightly=""
nightly_partition=()
tests_phase=tests
run_shared_checks=1
if [[ "${1:-}" == "--nightly" ]]; then
    shift
    nightly=1
    export CLICK_NIGHTLY=1
    if [[ "${1:-}" == "--shard" ]]; then
        shard="${2:?expected a nightly shard such as 1/3}"
        shift 2
        if [[ ! "$shard" =~ ^[1-9][0-9]*/[1-9][0-9]*$ ]] || (( ${shard%/*} > ${shard#*/} )); then
            echo "invalid nightly shard: $shard" >&2
            exit 2
        fi
        nightly_partition=(--partition "hash:$shard")
        tests_phase="tests-$shard"
        # The fixture binaries parallelize internally and run exactly once.
        [[ "$shard" == 1/* ]] || run_shared_checks=""
    fi
fi

ci_build=""
ci_artifacts=""
nextest_args=("$@")
if [[ -n "$nightly" ]]; then
    # The general Adler expansion audit runs several independent verifier
    # sessions within one CLI deadline. Optimize the two proof crates for
    # both nightly phases, keeping test assertions and overflow checks.
    nextest_args+=(--run-ignored all --profile nightly
        --config profile.test.package.click-kernel.opt-level=1
        --config profile.test.package.click-verifier.opt-level=1)
fi
if [[ "${1:-}" == "--ci-prepare" ]]; then
    ci_build=1
    ci_artifacts="${2:?usage: scripts/check.sh --ci-prepare ARTIFACTS}"
elif [[ "${1:-}" == "--ci-warm-cache" ]]; then
    ci_build=1
fi

# A few expansion regressions recurse deeply enough to overflow the default
# per-test thread stack on otherwise healthy runners.
export RUST_MIN_STACK="${RUST_MIN_STACK:-8388608}"

# With `CLICK_NIGHTLY_REPORT_DIR` set, the nightly records each phase's time
# and exit status, and keeps nextest's JUnit results, for
# `scripts/nightly-report.py` (`docs/internals/testing.md`, "Nightly report").
report_dir="${CLICK_NIGHTLY_REPORT_DIR:-}"
record_phase() {
    [[ -n "$report_dir" ]] || return 0
    mkdir -p "$report_dir"
    printf '%s\t%s\t%s\n' "$1" "$2" "$3" >> "$report_dir/phases.tsv"
}
keep_junit() {
    local junit="${CARGO_TARGET_DIR:-target}/nextest/nightly/junit.xml"
    [[ -n "$report_dir" && -f "$junit" ]] || return 0
    mkdir -p "$report_dir"
    mv "$junit" "$report_dir/junit-$1.xml"
}

clippy_status=0
if [[ -z "$ci_build" && -n "$run_shared_checks" ]]; then
    run_quality_checks
    if [[ -n "$nightly" ]]; then
        phase_started=$SECONDS
        cargo clippy --all-targets -- -D warnings || clippy_status=$?
        record_phase clippy $((SECONDS - phase_started)) "$clippy_status"
        if [[ "$clippy_status" -ne 0 ]]; then
            echo "warning: Clippy failed; continuing with nightly tests" >&2
        fi
    fi
fi

# Frontend tests use the pinned C++ exporter and Charon. CI and nightly can
# build both. The ordinary local gate uses an existing Charon executable or
# bundle. CLICK_REQUIRE_FRONTENDS=1 makes a missing frontend an error.
if [[ -n "$ci_build" ]]; then
    CLICK_REQUIRE_FRONTENDS=1
fi
skipped_frontends=()
frontend_missing() {
    local name="$1" reason="$2" suites="$3"
    if [[ -n "${CLICK_REQUIRE_FRONTENDS:-}" ]]; then
        echo "error: the $name frontend is required (CLICK_REQUIRE_FRONTENDS is set):" >&2
        echo "$reason" >&2
        exit 1
    fi
    skipped_frontends+=("$name ($suites): $reason")
    echo "warning: skipping $suites; the $name frontend is unavailable:" >&2
    echo "$reason" >&2
}
# Removes each named `--test NAME` pair from `unit_targets`.
drop_test_targets() {
    local kept=() index=0 name dropped
    while [[ "$index" -lt "${#unit_targets[@]}" ]]; do
        if [[ "${unit_targets[$index]}" == --test ]]; then
            dropped=""
            for name in "$@"; do
                if [[ "${unit_targets[$((index + 1))]}" == "$name" ]]; then
                    dropped=1
                fi
            done
            if [[ -z "$dropped" ]]; then
                kept+=(--test "${unit_targets[$((index + 1))]}")
            fi
            index=$((index + 2))
        else
            kept+=("${unit_targets[$index]}")
            index=$((index + 1))
        fi
    done
    unit_targets=("${kept[@]}")
}

# The C++ exporter is built before the Rust tests so a broken pinned LLVM
# fails clearly. Ordinary artifact loading does not execute it; only explicit
# import refresh and its focused tests do.
if reason="$(scripts/build-cpp-exporter.sh --check 2>&1)"; then
    export CLICK_CPP_EXPORTER
    CLICK_CPP_EXPORTER="$(scripts/build-cpp-exporter.sh)"
else
    frontend_missing "C++" "$reason" \
        "tests/cpp_import.rs, tests/bitcoin_core_money_range.rs, tests/libcxx_span.rs, tests/libcxx_functional.rs and the C++ mdtest import freshness check"
    drop_test_targets cpp_import bitcoin_core_money_range libcxx_span libcxx_functional
fi

if [[ -n "$ci_build" || -n "$nightly" ]]; then
    if reason="$(scripts/build-charon.sh --check 2>&1)"; then
        export CLICK_CHARON
        CLICK_CHARON="$(scripts/build-charon.sh)"
    else
        frontend_missing "Rust (Charon)" "$reason" "tests/rust_import.rs"
        drop_test_targets rust_import
    fi
elif [[ -n "${CLICK_CHARON:-}" ]]; then
    export CLICK_CHARON
elif [[ -x "$PWD/target/charon/debug/charon" && -x "$PWD/target/charon/debug/charon-driver" ]]; then
    export CLICK_CHARON="$PWD/target/charon/debug/charon"
else
    frontend_missing "Rust (Charon)" \
        "Set CLICK_CHARON to an existing executable or bundle, or run scripts/build-charon.sh separately." \
        "tests/rust_import.rs"
fi

# The gate needs nextest: `.config/nextest.toml` holds the per-test time
# budgets, and prover regressions usually manifest as hangs, which must be
# killed and named rather than waited on. Plain `cargo test` has no such
# containment, so the gate refuses to run without nextest instead of
# silently running unbounded.
if ! command -v cargo-nextest >/dev/null 2>&1; then
    echo "error: cargo-nextest not found; the gate needs its per-test time budgets" >&2
    echo "Prepare this machine with:" >&2
    echo "    scripts/setup-environment.sh" >&2
    exit 1
fi

if [[ -n "$ci_build" ]]; then
    archive_args=()
    if [[ -n "$ci_artifacts" ]]; then
        mkdir -p "$ci_artifacts"
        archive_args=(--archive "$ci_artifacts/tests.tar.zst")
    fi
    # CI restores `master`'s incremental state. rustc 1.98.1 can panic
    # reusing it ("encountered incremental compilation error with
    # evaluate_obligation") after a change to an auto-trait's inputs, and
    # does so on every retry. Clearing the incremental state and building
    # once more removes that failure; a real compile error fails again.
    if ! scripts/fast-gate-build.sh "${archive_args[@]}" > /dev/null; then
        echo "warning: build failed; retrying without the restored incremental state" >&2
        rm -rf "${CARGO_TARGET_DIR:-target}/debug/incremental"
        scripts/fast-gate-build.sh "${archive_args[@]}" > /dev/null
    fi
    [[ -n "$ci_artifacts" ]] || exit 0
    tar -cf "$ci_artifacts/exporter.tar" \
        -C "$(dirname "$CLICK_CPP_EXPORTER")" "$(basename "$CLICK_CPP_EXPORTER")"
    mkdir -p "$ci_artifacts/rust"
    tar -czf "$ci_artifacts/rust/charon.tar.gz" \
        -C "$(dirname "$CLICK_CHARON")" "$(basename "$CLICK_CHARON")" charon-driver
    scripts/charon-runtime.sh pack "$ci_artifacts/rust/rust-runtime.tar.zst"
    exit 0
fi

suite_status=$clippy_status
if [[ -n "$nightly" ]]; then
    # Report both nightly selections even when the first one fails.
    phase_started=$SECONDS
    phase_status=0
    cargo nextest run "${unit_targets[@]}" --filterset "$unit_filter" \
        "${nightly_partition[@]}" "${nextest_args[@]}" || phase_status=$?
    record_phase "$tests_phase" $((SECONDS - phase_started)) "$phase_status"
    keep_junit tests
    [[ "$phase_status" -eq 0 ]] || suite_status=$phase_status
    [[ -n "$run_shared_checks" ]] || exit "$suite_status"
    phase_started=$SECONDS
    phase_status=0
    cargo nextest run "${fixture_targets[@]}" --filterset "$fixture_filter" \
        --test-threads 1 --no-capture "${nextest_args[@]}" || phase_status=$?
    record_phase fixtures $((SECONDS - phase_started)) "$phase_status"
    keep_junit fixtures
    [[ "$phase_status" -eq 0 ]] || suite_status=$phase_status
else
    # Keep this file for both runs. nextest uses the executables directly;
    # it does not ask Cargo to compile them again for each selected suite.
    metadata="$(mktemp)"
    trap 'rm -f "$metadata"' EXIT
    scripts/fast-gate-build.sh > "$metadata"
    fixture_filter='test(gate_tests::mdtests::) | test(=gate_tests::examples::example_projects)'
    unit_filter="not ($fixture_filter)"
    for skipped in "${skipped_frontends[@]}"; do
        case "$skipped" in
            C++*) unit_filter+=" & not (test(gate_tests::cpp_import::) | test(gate_tests::bitcoin_core_money_range::) | test(gate_tests::libcxx_span::) | test(gate_tests::libcxx_functional::))" ;;
            Rust*) unit_filter+=" & not test(gate_tests::rust_import::)" ;;
        esac
    done
    cargo nextest run --binaries-metadata "$metadata" \
        --filterset "$unit_filter" "${nextest_args[@]}"
    # Each corpus uses every core, so run the aggregate checks one at a time.
    cargo nextest run --binaries-metadata "$metadata" \
        --filterset "$fixture_filter" --test-threads 1 --no-capture "${nextest_args[@]}"
fi

# Report the budget every run, so a gate that has crept past it is seen the
# day it does and not a week later.
elapsed=$((SECONDS - gate_started))
printf 'gate finished in %dm%02ds\n' $((elapsed / 60)) $((elapsed % 60))
# Report-only, like the time above: the examples over the proof-size budget
# (`docs/internals/verification-efficiency.md`, "Proof-size budget").
python3 -I scripts/proof-ratio.py --over
if [[ "${#skipped_frontends[@]}" -gt 0 ]]; then
    echo "warning: this gate run was partial; CI runs the skipped suites:" >&2
    for skipped in "${skipped_frontends[@]}"; do
        echo "  skipped $skipped" >&2
    done
fi
if [[ -z "$nightly" && "$elapsed" -gt 600 ]]; then
    echo "warning: the gate took longer than its ten-minute budget; move slow tests to the nightly gate (docs/internals/testing.md)" >&2
fi
exit "$suite_status"
