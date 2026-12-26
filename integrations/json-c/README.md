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

[release]: https://github.com/json-c/json-c/tree/05180c1fa385eb39274cf0a17223da1b82832773
