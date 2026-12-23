# Lane 28 final report (18:56 UTC): stale facts

Merged: 105 (#7615). Found: 99, 103, 105, 108, 137, 140, 151, 160, 212, `program::x` half of 127 (#7765, lane 18).
Waiting for the user, both gates pass on db0936f8 merges (not on later master; both merge cleanly):
- #7654 with its follow-up `s28-pair` 2b8645be: +630/-62 in src (320 of them lane 10's). Cost: a theorem that reads two arrays and
  uses their addresses needs both at one state; a read through a pointer of unknown state is refused when arrays differ in state.
- "expire predicate facts" (151, 160), `s28-next` 8b0f41da: +301/-69 more. Cost: a fact about a predicate that reads beyond its own
  parameters' blocks ends at any later write; re-establish it or name the state with `at(..)`.
Both exist only in its container beyond 9ec9b2c3; asked to push the first and send the second as a patch.
Defects accepting nothing false: a missing separation before a byte store at a symbolic index is called an internal error;
`exact(p[1]) == 1` not found after `p[i] = 3` with `i != 1`; `old(..)`/`at(..)` in an Integer fold's lambda gives an internal error.
Untested suspicions: reuse in `expansions_by_support_occurrence`; `held(..)` and `contract_stated_result` across state changes; Rust
slice parameters under the 99 refusal; `viewable` in a theorem clause. 72 is not fixed by #7654.
Not verified: nightly, cJSON, json-c; `program::result` together with lane 9's binders.
