# Lane 8 final report (19:03 UTC): assumption reasoning

Merged: #7657, #7717 (its repair). For the user: #7746 (178, 214) at 3eae8226, 309 lines, two documented rules, CI green; lanes 18 and
29 clear, lane 2 pending. Cost: after a call that produces `*result` two true claims need one more step (`have g3 == 5 by { close(); }`).
Open: 269 (recursive produced resource keeps earlier values; design with lane 17, not built).
Defects accepting nothing false: `direct_constant_element_index` (see held-patches/element-index-wrap.md); `owns p[0..536870913]`
panics; "a generated prerequisite has no Surface form"; an external function that a `verifying` source also defines is an internal error.
Suspicions: `memory_range_still_available` (path_facts.rs:12), `proves_exists_from_facts`, `one_element_gap_separates_bytes`,
`never_address_taken_local_versus_pointer_value` (decides by name).
Not verified for #7746: nightly, other Adler tests, C++ attacks; the audits and cJSON ran before the last master merges.
