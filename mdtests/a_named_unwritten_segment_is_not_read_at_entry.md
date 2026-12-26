# A named `uninitialized(...)` segment is unwritten at entry

The caller does not say that `*p` was written, so `peek` may not read it. Naming the
clause does not change that.

```c filename=named.c
int peek(int *p) { return *p; }
```

```click
verifying "named.c";

int32 peek(int32* p) {
    owns cell: uninitialized(*p);
    ensures result == result;
} by {
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
