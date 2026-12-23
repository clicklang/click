# Lane 13 final report (19:10 UTC): calls and contracts

Merged: 19 (#7582), 92 (#7617), 20 (#7643), 199 (#7684), 158, 200, 206 (#7702), 258 (#7744). Open: 241 SEVERE (#7776, 59c6f01f, auto-merge on).
For the user: 256 SEVERE (claude/soundness-13-guard-bounds 430a64f0, 165 lines, tested on b594b2bd): a resource guard that mixes
signed and unsigned lets it state a fact about a cell it does not own.
It said lane 6's 43c5f397 lost two mdtests of #7702; lane 6's later 067925c8 reports only the ownership-boundary test failing.
Suspicion: `evaluate_function_declared_resource_spec` with `selected_instance_resource_load_values` (14 programs, nothing false).
Defects accepting nothing false: `owns p[(n as uint8)..]` gives an internal error; a caller that knows `0 < n` against a contract's
`0 <= n` cannot tell two new blocks apart; two tests run close to their 30 s limit (`standard_library_theorems_are_proved_by_their_own
_entry_point`, `rewriting_a_pointer_cell_address_names_the_complete_read`).
Not verified: Rust, nightly, C++ attacks on 241 and 256.
