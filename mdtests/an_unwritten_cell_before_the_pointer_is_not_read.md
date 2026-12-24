# An unwritten cell before the pointer is not read

The clause owns two cells before `p` and says nothing wrote them, so `p[-2]`
has no value to read.

```c filename=an_unwritten_cell_before_the_pointer_is_not_read.c
int below(int *p) {
    return p[-2];
}
```

```click
verifying "an_unwritten_cell_before_the_pointer_is_not_read.c";

int32 below(int32* p) {
    owns uninitialized(p[-2..0]);
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
