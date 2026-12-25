After a `memcpy` into allocated storage, a proof holds a `representation(...)` fact. Click wrote it back as source that it could not read:

| | Fact as Click writes it |
| --- | --- |
| Before | `representation(region(12).allocation, 0u64, 16u64) == representation(buf, 0u64, 16u64)` (refused: `representation` expects `uint8` data) |
| After | `representation(((region(12).allocation as (void *)) as (uint8 *)), 0u64, 16u64) == representation(buf, 0u64, 16u64)` (lowers to the same fact) |

`region(N).allocation` has the type `malloc`'s result was stored at, while the parameter takes `uint8[]`. Predicate arguments already got this byte view from `spelled_at_character_view`; array arguments of functions now use the same helper.

No broken `click expand` output was found: expanded proofs did not write these facts out. The bad text matters when someone copies such a fact into a proof.

Not fixed: one `representation` fact in `a_first_statement_passes_the_address_of_a_64_bit_parameter.md`, which copies from a parameter's address, still lowers differently.

```text
Design check
- Part: raising facts to Surface syntax (outside the fast/slow split: it proves nothing and adds no search)
- Why this part: the kernel fact is right; only its spelling had the wrong pointer type
- Fast: no checking step changes. One keyed lookup of the region's recorded allocation per raised array argument that names an allocation; no scan, no new scaling test
- Slow: not applicable
- Fact-stable: lowering is unchanged; no facts are read
- Failure: if the region has no recorded allocation, the fact is reported as unraised, as for predicate arguments
```

## Checks

On 48aa0247e9:
- Gate: 10,975 + 5 tests pass. It took 29 minutes on a 4-core machine with one build job, over the ten-minute budget. Clippy passes.
- Unit and scaling tests, including nightly ones: 12,504 of 12,506 pass, including the new `a_representation_of_an_allocation_round_trips_as_its_byte_view`. The 2 failures also occur on master 492694f3e9 without this change: `observing_one_composite_ignores_same_shape_owners` (since #7869), and `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic`, whose work count varies between runs (it failed 4 of 8 runs on master).

On the same change built on master 110ffca768:
- Raise-lower audit, whole repository: 117 failing, 146 before. The 29 `representation` facts that did not lower are gone; nothing new fails.
- Expansion audit, whole repository in two runs: 4 failures in 3 mdtests. The same ones fail without this change at that base.

Not run: the fact-stability audit (this changes only raising) and the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
