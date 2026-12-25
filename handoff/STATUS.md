# Lane 6, paused

- `row-350.patch`: ready; needs #7938 on master first. The PR text went to the coordinator.
- `row-351.patch`: apply after 350 with `git am` (two commits). The second counts a
  known block's size as evidence, so pointers into globals pass again. Gate,
  scaling tests, Clippy and the fact-stability audit pass. Not run on this
  version: the raise-lower audit, the expansion audit, the Rust import tests,
  json-c and cJSON (the first version passed cJSON and json-c).
  Needs the user's decision.
- `row-341-wip.patch`: a sketch on b42485bebc. Its scaling test and its three
  rejected mdtests have never run.
- Overlapping arguments: `overlap-table.py` writes a table of 99 programs, and
  `run-table.py` runs one (`CLICK=<binary>`); no false claim accepted on
  e15772ec61, not run on master. `overlap-generator.py <letter> <from> <to>`
  makes random programs (`SYM=1` for symbolic indexes); 600 on master
  7cd2653e01, no false claim accepted, none finished on e15772ec61.
  Both scripts contain scratch paths to change.
- Not started: lane 9's request to run the earlier tables on 7725b2bd0b, and
  timing 350 against 350 + 351 (cJSON took 127.1 s and 135.7 s with equal work).

`handoff/` must not reach master.
