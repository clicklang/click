# An unwritten range across the pointer is not read

The range starts before `p` and ends after it. `p[0]` is one of its cells.

```c filename=an_unwritten_range_across_the_pointer_is_not_read.c
int across(int *p) {
    return p[0];
}
```

```click
verifying "an_unwritten_range_across_the_pointer_is_not_read.c";

int32 across(int32* p) {
    owns uninitialized(p[-2..2]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
