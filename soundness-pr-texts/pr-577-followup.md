# Find a held cell under an equal pointer after a call lost its neighbour

Design check
- Part: resource lookup and the loop clause's claims (fast)
- Why this part: every read, store and call selects its owner this way, so a program that names the cell by another pointer can't pass without it
- Fast: the address class of the access and of the range's base; one value lookup per index in the address. Scaling tests at 4, 16, 64 and 256 unrelated or related ranges and names: `a_cell_at_indices_of_known_value_is_found_by_its_place`, `a_loop_clause_takes_its_claims_through_an_equal_pointer`
- Slow: nothing
- Fact-stable: no lowering is touched
- Failure: the same refusals as before (`missing resource fact ...`, `read of uninitialized storage`)

#8273 refused these correct programs. A piece that a call takes and gives back rejoins the range it was cut from; the range then holds an unwritten part, counted from its own base.

- **A read through an equal pointer.** With `q == p + 1`, `q[1]` was compared with the written part of `p[0..4]` under its own name. It is now spelled from the range's base first.
- **A loop clause that names the bytes by an equal pointer.** `owns q[0..2]` in a loop took none of the claims that `p[0..4]` has. It now takes them where the two bases are a known constant apart.
- **A cell at several indices.** `x[k]` with `x == p + j` is now found in the range that holds it by the known values of `j` and `k`. This failed for a range no call had split too, so programs refused before #8273 are gained as well.

Reading a cell that is still unwritten through the other pointer, losing a cell again at the end of a loop pass, and reading one element past the held range stay refused; each has a test.

Copies with `memcpy` need nothing here: since #8291 they are proved with the laws of `click::bytes`.

Checked for wrong programs on an earlier base, with the same change:
- 3,000 random programs with equal pointers, known indices and loops: no wrong program accepted, none lost.
- A separate set of 2,244 programs: 6 gained, none lost, and none of 1,342 false claims accepted.
- 29 sets of correct programs: 67 gained, none lost.

Tests, on this change together with three other small ones (each PR's own CI runs it alone):
- `scripts/check.sh`: 11,657 tests and 5 more pass; Clippy and `rustfmt` pass on this head.
- About 5,370 mdtests, examples and design files compared with master a8944eca49: no existing file lost.
- Raise-lower and fact-stability audits: no new entry.
- Not run: the full nightly suite. Of 695 nightly tests picked, 693 passed; the other two, `mixed_width_owned_entry_work_is_independent_of_segment_length` and `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic`, fail on master too.

Known remainder: 3 correct programs among those 3,000 were accepted before #8273 and are still refused, as on master.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
