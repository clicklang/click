# Answer lookups in an empty resource input from its index

```text
Design check
- Part: memory equality index, resource lookup (fast)
- Why this part: every contract return looks up its produced controls in the set of consumed ones, which is usually empty.
- Fast: the lookup reads `payload_is_empty`, three constant-time checks, then the query's address class. Test `an_empty_input_is_searched_without_walking_aliases` at 4, 16 and 64 aliases.
- Slow: not touched
- Fact-stable: no lowering or evaluation of terms changes
- Failure: unchanged; an empty input still supplies nothing
```

A graph stores registered memory frames by resource change history. An input nothing was added to has no history, so it could never be found. Every lookup in it was treated as unregistered and walked all aliases of the pointer. This started with #8076, which removed registration during lookups.

An empty input's index is complete, so `memory_query_in_graph` now answers from it.

| Work at 4, 16, 64 aliases | Before #8076 | master | This change |
| --- | --- | --- | --- |
| Return of a composite parameter | 165, 165, 165 | 191, 239, 431 | 172, 172, 172 |
| Lookup in an empty input (new test) | not measured | 28, 76, 268 | the same at every size |

This repairs the nightly test `composite_parameter_footprints_scale_with_parts_not_the_frame_or_alias_classes`.

## Validation

On d5098900f2: the full gate passed (11,329 + 5 tests), as did kernel Clippy with warnings denied. Both tests above fail without the change. Of the kernel's nightly scaling tests, eight still fail; the same eight fail on master, and other changes address them. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
