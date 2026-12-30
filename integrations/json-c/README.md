# json-c 0.18

Click verifies the two version queries in the unchanged json-c 0.18 release,
commit [05180c1fa385eb39274cf0a17223da1b82832773][release]. The
[version proof](version.click) checks that `json_c_version_num()` returns 4608
and that `json_c_version()` returns a pointer to the five readable bytes
`0.18\0`. This extends the [0.17 version example](../../examples/jsonc-existing-source/SOURCE.md)
to a real build configuration with CMake's generated `config.h`.

## Reproduce

On x86-64 Linux with Git, CMake, GCC at `/usr/bin/gcc`, and Click on `PATH`:

```sh
git clone --branch json-c-0.18 --single-branch https://github.com/json-c/json-c.git
integrations/json-c/verify.sh json-c version
```

Set `CLICK` to an absolute path to use a particular binary. The script uses
`git archive` to extract the pinned revision to a temporary directory, leaving
the checkout untouched. Click imports the selected translation unit with the
static library build's include paths and feature defines. Its x86-64 Linux
userspace profile supplies `_REENTRANT` via `-pthread` and uses C11 and modeled
system headers. This was tested with GCC 14.2 and CMake 3.31.

## Array list

```sh
integrations/json-c/verify.sh json-c array-list
```

The [array length proof](array-list.click) verifies that
`array_list_length()` returns the stored length of a readable array list.
The import selects `array_list_length` as its only function root. This makes
Click check the original accessor and the list declaration while leaving the
unrelated allocator body outside the dependency closure.

```sh
integrations/json-c/verify.sh json-c array-index
```

The index proofs share a capture with `array_list_get_idx` as its only
function root. Two sidecars cover the cases for the `size_t` index.

- [Out of range](array-index-out-of-range.click). When the index is at least
  the stored length, the function returns `NULL`. The proof views only
  `arr->length`.
- [In range](array-index-in-range.click). When the index is less than the
  stored length, the function returns the pointer in the selected slot.
  The proof views the length, the backing-array pointer field, and that one
  slot. Ownership of the object the pointer refers to is unnecessary.

## Delete the last entry

```sh
integrations/json-c/verify.sh json-c array-delete-tail
```

The [tail-deletion proof](array-delete-tail.click) verifies the unchanged
`array_list_del_idx()` for `count == 1` and `idx + 1 == length`. It returns
zero, sets the length to `idx`, and retains the backing pointer. For any
caller-selected `observed < idx`, the pointer in that earlier slot is unchanged.
The proof assumes a release callback with no writes to modeled memory and the
[`memmove`](../../docs/reference/library/index.md#memmove) contract, which here
moves zero bytes. It covers any nonempty list that meets these preconditions.
Deleting an interior range, where `memmove` moves the later slots down, is not
proved yet.

## Reject invalid deletions

```sh
integrations/json-c/verify.sh json-c array-delete-invalid
```

The [invalid-range proof](array-delete-invalid.click) verifies that
`array_list_del_idx()` returns `-1` and preserves the length when the start
index is at least the current length or the mathematical sum of the start
and count exceeds that length. The sum is taken over integers, so the claim
includes a sum that would overflow `size_t`. The proof needs only a view of
the length field and establishes that execution returns before the release
callback or `memmove`.

## String length

```sh
integrations/json-c/verify.sh json-c string-length
```

Three sidecars share a capture of `json_object.c` rooted at
`json_object_get_string_len`.

- [Null](string-length-null.click) proves that a null object pointer returns zero.
- [Non-string](string-length-nonstring.click) proves that a readable type tag
  other than `json_type_string` returns zero.
- [String](string-length.click) proves that a nonnull object with the
  `json_type_string` tag returns the magnitude of its readable `len` field
  when that magnitude fits in a signed `int`. The helper contracts establish
  the pointer conversion and the 64-bit magnitude. The caller uses the
  helper's result to prove that the conversion to `int` preserves the length.

## String data

```sh
integrations/json-c/verify.sh json-c string-data
```

The sidecars share a capture rooted at `get_string_component` and verify that
helper and `get_string_component_mutable`. The signed `len` field selects the
storage representation.

- [Inline](string-data-inline.click) proves that a nonnegative `len` selects
  the address of `idata[0]` and preserves a view of that declared byte.
- [Heap-backed](string-data-heap.click) proves that a negative `len` selects
  the pointer stored in `pdata`.
- [Heap payload](string-data-heap-payload.click) proves that a negative `len`
  within the signed `int` magnitude bound selects `pdata` and preserves the view
  of its `-len` payload bytes.
- [Const inline payload](string-data-const-inline-payload.click) proves that
  `get_string_component` returns the address of `idata[0]` and preserves a byte
  view of the `len` payload bytes in the backing allocation.
- [Const heap payload](string-data-const-heap-payload.click) proves that
  `get_string_component` also returns `pdata` with its full readable payload.
  This contract uses a `uint64` byte range and covers negative lengths whose
  magnitude fits in `ssize_t`.

## Public string getter

```sh
integrations/json-c/verify.sh json-c string-getter
```

For a nonnull object tagged `json_type_string`, the two proofs check
`json_object_get_string` against the original source. Given a readable
payload, the getter returns its starting address and preserves a view of
all payload bytes. The [inline case](string-getter-inline.click) covers
`len >= 0`, including empty strings. The [heap case](string-getter-heap.click)
covers negative lengths whose magnitude fits in `ssize_t`.

The non-string fallback uses `printbuf_new` and `printbuf_reset`. Both
external contracts require `false`, so any path reaching either call would
fail verification.

## Print buffer

```sh
integrations/json-c/verify.sh json-c printbuf
```

The [printbuf proof](printbuf.click) verifies `printbuf_reset` and
`printbuf_free` against unchanged `printbuf.c` with those two functions as the
capture roots.

- `printbuf_reset` zeroes `p->bpos`, writes the leading NUL byte `p->buf[0]`,
  and preserves `p->buf` and `p->size`.
- `printbuf_free` consumes an `owned_printbuf(p)` resource for both null and
  nonnull pointers, freeing both `p->buf` and `p` when nonnull.

```sh
integrations/json-c/verify.sh json-c printbuf-new
integrations/json-c/verify.sh json-c printbuf-append
```

- [New](printbuf-new.click) verifies `printbuf_new`: a nonnull result owns the
  structure and its 32-byte buffer with both allocations, and holds the empty
  string. A null result leaves nothing allocated.
- [Append](printbuf-append.click) verifies `printbuf_memappend` and the
  `printbuf_extend` it calls, with `realloc` growing the buffer.
  `printbuf_memappend` returns `size` and advances `p->bpos` by it, or returns
  `-1` with `p->bpos` unchanged. Both ways the caller keeps the buffer, with
  room for the terminating NUL. The contract does not say which bytes the buffer
  then holds.

The append contracts require sizes for which `printbuf_extend` does not
overflow, since the arms that reject the others store to `errno`, and Click's
[`__errno_location`](../../docs/reference/library/index.md#__errno_location)
contract gives no write access to it.

The encoder proofs below state the appended bytes, so they still model
`printbuf_memappend` through an `extern` contract.

## Encoding null and booleans

```sh
integrations/json-c/verify.sh json-c encode-null
integrations/json-c/verify.sh json-c encode-boolean
```

- [Null](encode-null.click) verifies `json_object_to_json_string_length` on
  `jso == NULL`: it stores `4` into `*length` and returns a pointer to the
  readable five-byte string `"null\0"`. Its `printbuf_new` and `printbuf_reset`
  extern contracts require `false`.
- [Boolean](encode-boolean.click) and
  [boolean top-level](encode-boolean-top.click) share a multi-file capture of
  `printbuf.c` (`printbuf_reset`, `printbuf_free`) and `json_object.c`
  (`json_object_boolean_to_json_string`, `json_object_to_json_string_length`).
  - `encode-boolean.click` verifies `json_object_boolean_to_json_string` (with
    `JSON_C_TO_STRING_COLOR` unset) against an `extern` `printbuf_memappend`
    contract: it appends `"true\0"` (returning `4`) or `"false\0"` (returning
    `5`), advances `pb->bpos`, and preserves `pb->buf[0..old(pb->bpos)]`.
  - `encode-boolean-top.click` verifies `json_object_to_json_string_length` on
    a nonnull boolean object with an existing print buffer and a serializer
    satisfying `BooleanSerializer`, composing the verified `printbuf_reset`
    implementation from `printbuf.click` with the serializer contract to prove
    the returned buffer bytes (`"true\0"` / `"false\0"`) and stored `*length`
    (`4` / `5`).

## Encoding plain strings

```sh
integrations/json-c/verify.sh json-c encode-string-plain
```

The [plain-string encoder proof](encode-string-plain.click) captures
`json_object.c` rooted at `json_object_string_to_json_string` (pulling in
`json_escape_str` and `get_string_component`) and verifies both functions
against an `extern` `printbuf_memappend` contract:

- `json_escape_str` handles arbitrary lengths `len <= INT_MAX` whose bytes all
  satisfy `plain_json_byte` (`32 <= b`, and not `"`, `\`, or `/`): it returns
  `0`, advances `pb->bpos` by `len`, preserves `pb->buf[0..old(pb->bpos)]`,
  copies `str[0..len]` verbatim into `pb->buf[old(pb->bpos)..]`, and
  NUL-terminates when `len > 0`.
- `json_object_string_to_json_string` (with `JSON_C_TO_STRING_COLOR` unset and
  a heap-backed plain string `s->len < 0`) calls `printbuf_memappend` for the
  opening and closing quotes around the verified `json_escape_str`, proving
  `result == 0`, `pb->bpos == old(pb->bpos) + n + 2`, surrounding `"` bytes,
  verbatim payload bytes in `pb->buf[init_bpos + 1..init_bpos + 1 + n]`, and
  the trailing NUL byte.

## Encoding escaped string characters

```sh
integrations/json-c/verify.sh json-c encode-string-escapes
```

The [escaped-character proof](encode-string-escapes.click) verifies
`json_escape_str` on single-byte inputs satisfying `simple_escape_byte`
(`\b`, `\n`, `\r`, `\t`, `\f`, `"`, `\`, and `/`) against an `extern`
`printbuf_memappend` contract:

- For `'/'` with `JSON_C_TO_STRING_NOSLASHESCAPE` (`flags & 16 != 0`), it
  appends `'/'` unescaped (`pb->bpos == old(pb->bpos) + 1`), preserves the
  prefix, and NUL-terminates.
- For all other named escapes (and `'/'` without `NOSLASHESCAPE`), it appends
  the two-byte escape sequence (`\b`, `\n`, `\r`, `\t`, `\f`, `\"`, `\\`, `\/`),
  advances `pb->bpos` by `2`, preserves the prefix, and NUL-terminates.

## Object type queries, boolean allocation/mutation, and reference counting

```sh
integrations/json-c/verify.sh json-c object-types
integrations/json-c/verify.sh json-c object-boolean-new
integrations/json-c/verify.sh json-c object-boolean-set
integrations/json-c/verify.sh json-c object-refcount
```

- [Object types](object-types.click) and [null object types](object-types-null.click)
  share a capture of `json_object.c` rooted at `json_object_is_type` and
  `json_object_get_type`: non-null objects return `jso->o_type` / `jso->o_type == type`,
  and `NULL` returns `json_type_null` (`0`) / `type == json_type_null`.
- [Boolean constructor](object-boolean-new.click) verifies `json_object_new`
  (allocating `sizeof(struct json_object_boolean)` and initializing `o_type`,
  `_ref_count == 1`, `_to_json_string`, `_pb == NULL`, `_user_delete == NULL`,
  and `_userdata == NULL`) and `json_object_new_boolean` (returning `NULL` on
  allocation failure, or an owned `maybe_boolean_object` with
  `o_type == json_type_boolean`, `_ref_count == 1`, `_pb == NULL`,
  `_userdata == NULL`, and `c_boolean == b`).
- [Boolean setter](object-boolean-set.click),
  [non-boolean rejection](object-boolean-set-nonbool.click), and
  [null rejection](object-boolean-set-null.click) share a capture rooted at
  `json_object_set_boolean`: `NULL` and non-boolean objects return `0`, and a
  `json_type_boolean` object writes `new_value` via `JC_BOOL(jso)->c_boolean`
  and returns `1`.
- [Refcount increment](object-refcount.click) and
  [null refcount](object-refcount-null.click) share a capture rooted at
  `json_object_get`: `NULL` returns `NULL`, and a non-null object with
  `jso->_ref_count < UINT32_MAX` passes the overflow assertion, increments
  `jso->_ref_count` by `1`, and returns `jso`.

## JSON tokener (decoder)

```sh
integrations/json-c/verify.sh json-c tokener-utf8
integrations/json-c/verify.sh json-c tokener-accessors
integrations/json-c/verify.sh json-c tokener-reset
integrations/json-c/verify.sh json-c tokener-free
```

All tokener proofs import `json_tokener.c` with Click's modeled userspace
system headers (including `<locale.h>` and `<strings.h>`).

- [UTF-8 validator](tokener-utf8.click) verifies `json_tokener_validate_utf8`
  with no external assumptions: when `*nBytes == 0`, ASCII bytes (`< 0x80`)
  return `1` with `*nBytes == 0`, valid 2/3/4-byte UTF-8 lead bytes return `1`
  and set `*nBytes` to `1`/`2`/`3`, and invalid lead bytes return `0` without
  changing `*nBytes`; when `*nBytes > 0`, continuation bytes (`0x80..0xBF`)
  return `1` and decrement `*nBytes`, while non-continuation bytes return `0`
  without changing `*nBytes`.
- [Tokener accessors](tokener-accessors.click) verifies `json_tokener_get_error`
  (returns `tok->err`), `json_tokener_set_flags` (stores `tok->flags`),
  `json_tokener_reset` on `tok == NULL` (returns without calling
  `json_object_put`, whose `extern` contract requires `false`), and
  `json_tokener_error_desc` (total contract across all `uint32` error codes,
  returning `json_tokener_errors[jerr]` for `jerr < 17` and the non-null
  `"Unknown..."` fallback message for `jerr >= 17`).
- [Tokener reset](tokener-reset.click) verifies `json_tokener_reset_level` for
  any symbolic `0 <= depth < 32` (resetting `tok->stack[depth]`'s `state`,
  `saved_state`, `current`, and `obj_field_name`) and non-null
  `json_tokener_reset` at `tok->depth == 0` (calling `json_tokener_reset_level`
  and resetting `tok->depth` and `tok->err` while preserving the reset stack
  frame).
- [Tokener free](tokener-free.click) shares a multi-file capture of `printbuf.c`
  (`printbuf_free`) and `json_tokener.c` (`json_tokener_free`), composing
  verified `json_tokener_reset_level`, `json_tokener_reset`, and `printbuf_free`
  to verify `json_tokener_free` for symbolic `1 <= tok->max_depth <= 32`,
  freeing `tok->pb->buf`, `tok->pb`, `tok->stack`, and `tok` without leaks.

[release]: https://github.com/json-c/json-c/tree/05180c1fa385eb39274cf0a17223da1b82832773
