Patches that wait for the user's answer. None has a pull request.

| Patch | Rows | Base | State |
| --- | --- | --- | --- |
| `7604-fixtures.patch` | none; two nightly mdtests changed by #7604 | d88f6c27 | both pass on 34a5f578 |
| `38-132-compiler-promises.patch` | 38, 132 | d65dee85 | prototype: 132 is active only under `CLICK_PROMISES=use`, a switch a real patch must drop; the first file alone is 38 |
| `62-arena-example.patch` | 62, loaded bases | e85f79cf6b | the arena example rewritten with a pointer field; verifies with the full rule on, which isn't in this patch; 76 s became 113 s, unexplained |
| `193-shared-literals.patch` | 193 | cdeea866 (#7665) | DO NOT USE: 3 library tests fail, `alias_candidates.rs` must change too; the corrected version (about 30 lines) is coming from lane 6 |
