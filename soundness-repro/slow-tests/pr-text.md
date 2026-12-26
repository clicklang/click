**Title:** Keep two slow gate tests well under their limit

Two gate tests ran close to their 30-second limit and timed out when the machine was busy.

- `rewriting_a_pointer_cell_address_names_the_complete_read` took 24 s in a debug build. Its second program was an mdtest whose false claim searches to the whole budget. A program with one owned cell reaches the same rewritten goals, and the test now checks that they occur. It takes 4 s.
- `charon_core_methods_verify_against_their_library_contracts` took 15 s. It verified a sidecar and six wrong variants of its items. The variants are now two tests of their own, and every check is kept. The three take 8 s, 4 s and 2 s.

Only tests change: 2 files, +124 −30.

The mdtest the first test no longer reads, `a_pointer_field_fact_is_not_carried_across_a_store_to_the_field.md`, is itself unchanged. The nightly raise-lower audit still reads every fact its search raises.

## Checks

On 8bbc6801fb, on master 885d3badc1: the four tests passed in each of three runs, one test at a time. Clippy and formatting are clean. The rest of the gate was not run.

No design check: the verifier does not change.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
