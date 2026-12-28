# a precondition guarded by a true literal comparison must still be proved

`0 == 0u64` holds, so the call owes `left != 0`, and nothing says that `bytes`
is non-null. See
`mdtests/a_literal_false_guard_leaves_no_call_obligation.md` for a count of 2.

```c filename=a_literal_true_guard_keeps_its_call_obligation.c
int32 compare(const uint8 left[], uint64 bytes);
int32 compare_nothing(const uint8 bytes[]) {
    return compare(bytes, 0);
}
```

```click
verifying "a_literal_true_guard_keeps_its_call_obligation.c";

extern int32 compare(const uint8 left[], uint64 bytes) {
    requires bytes == 0u64 implies left != 0;
    ensures result == 0;
}

int32 compare_nothing(const uint8 bytes[]) {
    ensures result == 0;
}
```

```expect
fail: unproved obligation: `0 == 0u64 implies bytes != 0`
```
