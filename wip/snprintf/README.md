# Daybreak handoff

This commit contains scratch inputs and unintegrated interface drafts. Drop this directory before submitting the fixes and move the remaining counterexamples to regression tests.

Run from the repository root with a freshly built Click.

    click verify --trace-proof run wip/snprintf/mixed-sn.md

This still verifies 1 == 2. The extra parameter q uses old(buf) and therefore supplies the same state at both calls. The actual read uses the pointer inside Box. Check the dependency of each read, including calls and shadowed bindings. The initial validation in src/surface/validation/definition_validation.rs only checks for the existence of a pointer or array parameter. The new validation scan also needs review for false positives. The original boxed, variadic and indirect variants are now rejected. The direct pointer control pointer.md correctly fails on the impossible postcondition.

    click audit mdtests/a_local_array_keeps_its_byte_view.md
    click audit mdtests/a_match_payload_names_a_displaced_byte.md
    click audit --records /tmp/prototype-audit wip/snprintf/prototype.md

Both reduced audits passed. The full prototype passed verification, 13 expansion sites and fact stability. Raise-lower still reported 17 failing facts out of 102. Look at byte-view casts around displaced pointer-returning calls and Int64Scaled offsets with pure function indices on local and pure call bases. Check the individual audit summaries even when the exit code is zero.

The prototype uses an external show to test the interface without replacing the Rust snprintf handler. The two Click drafts are not wired in. The real migration and caller updates remain to do.
