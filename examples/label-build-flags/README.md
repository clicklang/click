# Label build flags

A synthetic two-file C library with an ordinary `Makefile`: the worked example
of [Verify a function in your own project](../../docs/concepts/own-project.md).
The C is written as a C programmer would write it and is not adapted to Click.

| File | Role |
| --- | --- |
| `Makefile` | The real build: `-Iinclude -DLABEL_CAPACITY=32` |
| `include/label_config.h` | `LABEL_CAPACITY`, default 16, overridden by `-D` |
| `label.h` | Public prototypes, beside the sources |
| `label_fit.c` | `label_fit`, which uses the configured capacity |
| `label_copy.c` | `label_measure` and `label_copy`, which call `strlen`, `memcpy`, and `label_fit` |
| `label.click` | One sidecar for both files |
| `click.project.json` | The project: one C unit for both files, with the build's flags |
| `.click/captures/manifest.json`, `.click/captures/label/` | The lock and preprocessed sources `click capture` wrote |

`label.click` proves that `label_fit` returns its input when it is below the
build's capacity of 32 and 31 otherwise, and that `label_measure` returns
that kept length for the C string it views, `views cstr_at(src, n)` at the
contract value parameter `let n: uint64;`: the whole length `n` when it is
below 32, and 31 otherwise. The unit passes
the `Makefile`'s `-Iinclude -DLABEL_CAPACITY=32` for both files; `<string.h>`
in `label_copy.c` resolves to Click's modeled header, so the `strlen` call is
checked against Click's library contract, which views the same string and
returns its length. The call to `label_fit` applies `label_fit`'s verified
contract.

`label_copy` also verifies: for a viewed source string and a separate 32-byte
destination buffer, it returns the same kept length, terminates the
destination at it, and copies that many bytes of the string,
`bytes::equal(dst, 0u64, src, 0u64, result)`. The proof shows that the string's
bytes, and so the copied ones, are written, and carries `memcpy`'s postcondition
past the terminator store `dst[n] = '\0'` from the point right after the call. The standard library model
accepts its `const char *` source without changing the C.

From this directory:

```sh
click capture
click verify label.click
```

`make` builds `liblabel.a` with a host compiler; Click does not use the
`Makefile`. The lock and the preprocessed sources are committed, so
verification needs no compiler; `click capture` refreshes them.
