# Keep the member's view of a raised byte element

In a call that passes `&s->data[i]`, where `data` is an array of bytes in a struct held as `owns *s`, the raised form of the pointer didn't lower back to the same pointer.

## Cause and change

The element is raised through a cast of the member's start to the element's pointer type. For a character type, a direct cast views the whole allocation, so the raised form had lost the member's bounds. It now goes through `Pointer` first, which keeps the member's view. Elements of other types are raised as before.

## Design check

- Part: raising (what expansion and diagnostics print)
- Why this part: only the printed form was wrong
- Fast: reads the element's own type; no fact and no collection
- Slow: not touched
- Fact-stable: lowering is not changed
- Failure: unchanged

## Checks

On `4f331fdaff`, merged with master 5c54db74b6: `scripts/check.sh` exit 0 (11,626 + 5 passed), Clippy exit 0, design sweep unchanged. Fact stability: 0 failing of 932,542. Raise-lower: 11 failing records, none added. New test: `a_byte_element_of_a_member_array_keeps_the_members_view`. No checked-in proof changes. Not run: nightly.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
