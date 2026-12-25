Title: Repair six nightly tests

Six nightly tests fail on 7cd2653e01, one of them only on some runs. Each commit repairs one cause.

- **Charge the same for interning an application another thread holds.** `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic` failed at random. Looking up a pure application compared its argument keys under the work meter, and the length of that comparison depended on what other threads had interned. Building the keys already charges for reading them, so comparing them now charges nothing. This is the only verifier change: it affects work counts, not what is proved. A new test checks that the charge is the same when another thread holds an equal application.
- **Expect a node's viewable bytes at the current state.** `a_symbolic_sizeof_viewable_range_raises_at_its_reading_state` expected `at(function.entry, ...)` around a fact that the opening `unfold` adds at the current state.
- **Read the canonical parity sidecars with the files they import.** `charon_canonical_examples_use_locked_native_artifacts` and `charon_legacy_parity_live_refresh_and_unchanged_contracts` read `examples/ordered-keys/compare.click` without its imports.
- **Bring two nightly example tests up to date.** `canonical_charon_examples_verify_locked_inputs` required every unit to be Rust, but `examples/ordered-keys` now has C++ units too. `local_interface_skips_only_the_assumed_body` used a C++ capture from before a684a26fc2 changed the exporter. Only that capture's two identity digests change, and `scripts/refresh-cpp-imports.sh` now covers it.

**Checks**

- `scripts/check.sh` passes.
- All six tests pass. The random one failed 0 of 40 runs, against 17 of 40 on master.
- Clippy reports the same five errors as master, none in lines this PR changes.
- The full nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
