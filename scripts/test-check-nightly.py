#!/usr/bin/env python3
"""Exercise gate frontend selection and nightly failure handling with stubs."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def executable(path, text):
    path.write_text("#!/usr/bin/env bash\nset -eu\n" + text)
    path.chmod(0o755)


with tempfile.TemporaryDirectory(prefix="click-check-nightly-") as directory:
    root = Path(directory)
    scripts = root / "scripts"
    scripts.mkdir()
    binaries = root / "bin"
    binaries.mkdir()
    (root / "src/scaling_tests").mkdir(parents=True)
    shutil.copyfile(Path(__file__).with_name("check.sh"), scripts / "check.sh")
    (scripts / "test-nightly-report.py").write_text("")
    for name in ["test-setup-environment.sh", "mdbook-build.sh"]:
        executable(scripts / name, "exit 0\n")
    # The copied driver runs this regression too during quality checks.
    (scripts / "test-check-nightly.py").write_text("")
    (scripts / "test-benchmark-verify.py").write_text("")
    (scripts / "proof-ratio.py").write_text("")
    executable(scripts / "build-cpp-exporter.sh", 'echo /stub/frontend\n')
    executable(scripts / "build-charon.sh", """
printf 'build-charon %s\\n' "$*" >> "$CHECK_TEST_LOG"
echo /stub/frontend
""")
    executable(scripts / "fast-gate-build.sh", 'echo "{}"\n')
    for name in ["rustfmt", "cargo-nextest"]:
        executable(binaries / name, "exit 0\n")
    executable(binaries / "cargo", '''
printf '%s\\n' "$*" >> "$CHECK_TEST_LOG"
case "$1" in
    clippy) exit "$CHECK_TEST_CLIPPY" ;;
    nextest)
        printf 'charon=%s\\n' "${CLICK_CHARON:-}" >> "$CHECK_TEST_LOG"
        if [[ " $* " == *" --no-capture "* ]]; then
            exit "$CHECK_TEST_FIXTURES"
        fi
        exit "$CHECK_TEST_UNITS" ;;
esac
''')
    for clippy, units, fixtures, expected in [
        (0, 0, 0, 0), (41, 0, 0, 41), (41, 42, 0, 42), (0, 0, 43, 43)
    ]:
        log = root / "commands.log"
        log.write_text("")
        report = root / "report"
        shutil.rmtree(report, ignore_errors=True)
        env = dict(os.environ, PATH=f"{binaries}:{os.environ['PATH']}",
                   CHECK_TEST_LOG=str(log), CHECK_TEST_CLIPPY=str(clippy),
                   CHECK_TEST_UNITS=str(units), CHECK_TEST_FIXTURES=str(fixtures),
                   CLICK_NIGHTLY_REPORT_DIR=str(report))
        result = subprocess.run(
            ["bash", str(scripts / "check.sh"), "--nightly", "--no-fail-fast"],
            env=env, capture_output=True, text=True,
        )
        assert result.returncode == expected, result.stdout + result.stderr
        runs = [line for line in log.read_text().splitlines() if line.startswith("nextest run ")]
        assert len(runs) == 2, log.read_text()
        assert "--no-capture" not in runs[0] and "--no-capture" in runs[1], runs
        assert all("--run-ignored all --profile nightly" in line for line in runs), runs
        for package in ["click-kernel", "click-verifier"]:
            setting = f"--config profile.test.package.{package}.opt-level=1"
            assert all(setting in line for line in runs), runs
        # Each phase is recorded for the nightly report with its own status.
        phases = [line.split("\t") for line in (report / "phases.tsv").read_text().splitlines()]
        assert [(name, status) for name, _, status in phases] == [
            ("clippy", str(clippy)), ("tests", str(units)), ("fixtures", str(fixtures))
        ], phases
    # Every unit selection keeps the same targets and gets one nextest
    # partition. Clippy and the unpartitioned fixture run belong to shard 1.
    unit_run, fixture_run = runs
    for index in range(1, 4):
        log.write_text("")
        shutil.rmtree(report, ignore_errors=True)
        shard = f"{index}/3"
        env.update(CHECK_TEST_UNITS="42", CHECK_TEST_FIXTURES="0")
        result = subprocess.run(
            ["bash", str(scripts / "check.sh"), "--nightly", "--shard", shard, "--no-fail-fast"],
            env=env, capture_output=True, text=True,
        )
        assert result.returncode == 42, result.stdout + result.stderr
        commands = log.read_text().splitlines()
        runs = [line for line in commands if line.startswith("nextest run ")]
        assert runs[0].replace(f" --partition hash:{shard}", "") == unit_run, runs
        assert f"--partition hash:{shard}" in runs[0], runs
        assert runs[1:] == ([fixture_run] if index == 1 else []), runs
        assert any(line.startswith("clippy ") for line in commands) == (index == 1)
        phases = [line.split("\t")[0] for line in (report / "phases.tsv").read_text().splitlines()]
        assert phases == (["clippy", "tests-1/3", "fixtures"] if index == 1 else [f"tests-{shard}"])
    env = dict(os.environ, PATH=f"{binaries}:{os.environ['PATH']}",
               CHECK_TEST_LOG=str(log), CHECK_TEST_UNITS="0", CHECK_TEST_FIXTURES="0")
    for name in ["CLICK_CHARON", "CLICK_NIGHTLY", "CLICK_REQUIRE_FRONTENDS"]:
        env.pop(name, None)
    cached_charon = root / "target/charon/debug/charon"
    for configured, cached in [(None, False), (None, True), ("/stub/charon", True)]:
        if cached and not cached_charon.exists():
            cached_charon.parent.mkdir(parents=True)
            for binary in [cached_charon, cached_charon.with_name("charon-driver")]:
                executable(binary, "exit 0\n")
        log.write_text("")
        gate_env = dict(env, CLICK_CHARON=configured) if configured else env
        result = subprocess.run(
            ["bash", str(scripts / "check.sh")],
            env=gate_env, capture_output=True, text=True,
        )
        commands = log.read_text()
        expected_charon = configured or (str(cached_charon) if cached else "")
        assert result.returncode == 0, result.stdout + result.stderr
        assert "build-charon" not in commands, commands
        assert f"charon={expected_charon}\n" in commands, commands
        assert ("not test(gate_tests::rust_import::)" in commands) == (not expected_charon), commands
        assert ("skipping tests/rust_import.rs" in result.stderr) == (not expected_charon), result.stderr

    shutil.copyfile(Path(__file__).with_name("audit.sh"), scripts / "audit.sh")
    release = root / "target" / "release"
    release.mkdir(parents=True)
    executable(release / "click", '''
if [[ "$2" != expansion ]]; then
    printf 'checked\\t12\\n' > "${CLICK_NIGHTLY_REPORT_DIR}/fact-stability.counts.tsv"
fi
exit "$CHECK_TEST_AUDIT_STATUS"
''')
    for audit, phase, status, counts in [
        ("expansion", "expansion", 1, ""),
        ("raise-lower", "raise-lower", 1, ""),
        ("fact-stability", "fact-stability", 0, "fact-stability\tchecked\t12\n"),
        (None, "audit", 1, "fact-stability\tchecked\t12\n"),
    ]:
        report = root / f"audit-{phase}"
        arguments = [audit] if audit else []
        result = subprocess.run(
            ["bash", str(scripts / "audit.sh"), *arguments],
            cwd=root, env=dict(env, CLICK_NIGHTLY_REPORT_DIR=str(report),
                               CHECK_TEST_AUDIT_STATUS=str(status)),
            capture_output=True, text=True,
        )
        assert result.returncode == status, result.stdout + result.stderr
        name, seconds, recorded_status = (report / "phases.tsv").read_text().strip().split("\t")
        assert (name, int(recorded_status)) == (phase, status)
        assert int(seconds) >= 0
        count_file = report / "counts.tsv"
        assert (count_file.read_text() if count_file.exists() else "") == counts

    # Both nextest modes must reuse the first test build's profile and then
    # select the entire workspace. Only nextest may write to stdout.
    # Exercise the wrapper selected by each build stage, including delegation
    # to an existing workspace wrapper.
    executable(binaries / "previous-wrapper", """
echo "wrapped $*"
""")
    executable(binaries / "cargo", """
compile() {
    CARGO_PKG_NAME="$1" "$RUSTC_WORKSPACE_WRAPPER" rustc -C opt-level=1 "$2"
}
[[ "$(compile click-kernel --test)" == "wrapped rustc -C opt-level=1 --test -C opt-level=0" ]]
[[ "$(compile click-kernel --crate-type=lib)" == "wrapped rustc -C opt-level=1 --crate-type=lib" ]]
[[ "$(compile click-verifier --test)" == "wrapped rustc -C opt-level=1 --test" ]]
printf '%s %s %s %s %s %s\\n' "$CARGO_BUILD_JOBS" "$CARGO_INCREMENTAL" \\
    "$CARGO_PROFILE_TEST_OPT_LEVEL" "$CARGO_PROFILE_TEST_LTO" "$CARGO_PROFILE_TEST_CODEGEN_UNITS" "$*"
""")
    targets = "--workspace --lib --features fast-gate"
    kernel = "--config profile.test.package.click-kernel.opt-level=1"
    archive = f"archive {targets} --archive-file gate.tar.zst"
    for arguments, jobs, low_memory, command in [
        ([], "5", "1", f"list {targets} --list-type binaries-only --message-format json"),
        (["--archive", "gate.tar.zst"], "1", "1", archive),
        (["--archive", "gate.tar.zst"], "4", "", archive),
    ]:
        build = subprocess.run(
            ["bash", str(Path(__file__).with_name("fast-gate-build.sh")), *arguments],
            env=dict(env, RUSTC_WORKSPACE_WRAPPER=str(binaries / "previous-wrapper"),
                     CLICK_LOW_MEMORY=low_memory, CARGO_BUILD_JOBS=jobs, CARGO_INCREMENTAL="1",
                     CARGO_PROFILE_TEST_OPT_LEVEL="0", CARGO_PROFILE_TEST_LTO="false",
                     CARGO_PROFILE_TEST_CODEGEN_UNITS="256"),
            check=True, capture_output=True, text=True,
        )
        # Automatic selection can also stage builds on a small host. The
        # normal parallel CI build needs the same optimized kernel either way.
        if low_memory or build.stderr:
            profile = f"{min(2, int(jobs))} 0 0 off 128"
            first_stage = f"{profile} test -p clicklang --lib --features fast-gate --features click-program/test-support {kernel} --no-run"
            assert build.stderr.strip() == first_stage, build.stderr
            profile = "1 0 0 off 128"
        else:
            profile = f"{jobs} 1 0 off 256"
        assert build.stdout.strip() == f"{profile} nextest {command} {kernel}", build.stdout

print("nightly driver: failure aggregation, phase recording and shard selection passed")
print("local gate: Charon selection checks passed")
print("audit driver: exit status and counts recorded independently")
