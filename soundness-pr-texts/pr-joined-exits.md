# Keep the views every loop exit holds when its exits join

After a loop with several exits, the exits are joined into one state. Joining installed the joined memory as if the program had stored to it, which dropped the views of memory that an owner supports, so a loop with a call that writes between two `break`s was refused. Joining is not a store, and now drops no view by itself.

A store before one `break` does drop that exit's views, and another exit may still have them. So each exit first keeps only the supported views that every exit still holds. Dropping such a view takes no authority, because its owner stays. An exit that gave an owned resource away still does not join with one that kept it.

The exits may also leave a local different. The joined state gives it a fresh value, and that is no store either, so it drops no view.

Cost: one persistent difference in each direction between each exit and the first, which visits only the entries they do not share. `join_view_support.rs` measures it at 4 to 256 unrelated resources.

Tests: three loops that verify (a call that writes between two breaks, a store before one break, and a local left different beside a nested view) and one that must stay refused (one exit gave a resource away).

Ran: all 12,033 library unit tests, the 126 mdtest and Rust import tests and the docs check on the commit before the last two merges of `master`; Clippy, the fact-stability and raise-lower audits (no new failures) and every file under `design/` and `examples/` (no difference) one merge later. About 147,000 generated programs: no false claim accepted, and no correct program refused that `master` accepts. Not run: nightly.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
