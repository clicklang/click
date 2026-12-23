Patches that wait for the user's answer. None has a pull request.

| Patch | Rows | Base | State |
| --- | --- | --- | --- |
| `7604-fixtures.patch` | none; two nightly mdtests changed by #7604 | d88f6c27 | both pass on 34a5f578 |
| `38-132-compiler-promises.patch` | 38, 132 | d65dee85 | prototype: 132 is active only under `CLICK_PROMISES=use`, a switch a real patch must drop; the first file alone is 38 |
| `62-arena-example.patch` | 62, loaded bases | e85f79cf6b | the arena example rewritten with a pointer field, 72 lines for 24 (branch commit 7ea4cda758); no slowdown; needs the full rule, which isn't in this patch |
| `193-shared-literals.patch` | 193 | c764b908 (#7665) | lane 6's corrected version, applies cleanly; 6,292 mdtests, all examples and 10,763 of 10,764 library tests pass (the other is near its time limit without it too); Rust importer tests, Clippy and nightly not run |
