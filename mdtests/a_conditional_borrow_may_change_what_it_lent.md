# A conditional borrow may change what it lent

The call may write `e`, so the value from before it is not kept.

```c filename=t.c
int parse(int *end);
int f(void) { int e = 7; parse(&e); return e; }
```

```click
verifying "t.c";

extern int32 parse(int32 *end) {
    if end != 0 {
        owns *end;
    }
    ensures 0 <= result;
}

int32 f() {
    ensures result == 7;
}
```

```expect
fail: `e` may have changed since earlier in this function
```
