# Splitting a borrowed Rust string

`split_header` scans a UTF-8 string for the first ASCII colon. It returns
two slices without allocating and preserves spaces and later colons.

| Input | First field | Second field |
| --- | --- | --- |
| `"café:茶:🍵"` | `"café"` | `"茶:🍵"` |
| `":value"` | `""` | `"value"` |
| `"key:"` | `"key"` | `""` |
| `"a：b"` (fullwidth colon) | `"a：b"` | `""` |
| `""` | `""` | `""` |

With the Click Rust frontend installed, run these commands in this directory.

```sh
click capture
click verify --locked headers.click
```

Only capture needs the frontend. The integration test captures a fresh copy
and runs locked verification with an empty executable search path.

The scan can visit a continuation byte. It only slices when it finds byte
58, so `utf8::ascii_boundaries` proves that both cuts are legal. The loop
invariant records that every earlier byte differs from 58. Together with
the exact returned slices, this proves that the first colon wins. If the
scan finishes, the entire input is the first field and the second is empty.
