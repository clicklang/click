# A reversed literal view range is a contract error

`views a[1..-1]` ends before it starts, with each bound read at its own
signedness. The contract is refused as a contract error.

```c filename=a_reversed_literal_view_range_is_a_contract_error.c
int32 probe(int32 a[]) {
    return 0;
}
```

```click checked-only
verifying "a_reversed_literal_view_range_is_a_contract_error.c";

int32 probe(int32 a[]) {
    views a[1..-1];
    ensures result == 0;
}
```

```expect
fail: `read` segment has an end before its start
```
