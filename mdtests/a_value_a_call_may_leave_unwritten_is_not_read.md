# a value a call may leave unwritten is not read

`clear` gives back the cell at `i` without its value, and `i` may be 2, so the
82 stored through the other name is not known to be there.

```c filename=a_value_a_call_may_leave_unwritten_is_not_read.c
void clear(int *c);

int f(int *a, int *d, int i) {
    d[2] = 82;
    clear(a + i);
    return a[2];
}
```

```click
verifying "a_value_a_call_may_leave_unwritten_is_not_read.c";

extern void clear(int32* c) {
    consumes c[0..1];
    produces uninitialized(c[0..1]);
}

int32 f(int32* a, int32* d, int32 i) {
    requires d == a;
    requires 1 <= i and i < 4;
    consumes a[1..4];
    ensures result == 82;
}
```

```expect
fail: read of uninitialized storage
```
