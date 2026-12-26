# A `_Bool` local written on one branch is refused

The two arms join before the read, and the first left 2 in `o`.

```c filename=branch.c
void set(unsigned char *p) { *p = 2; }

int f(int n) {
    _Bool o;
    if (n) set((unsigned char *)&o); else o = 1;
    return o;
}
```

```click
verifying "branch.c";

void set(uint8* p) {
    consumes uninitialized(p[0..1]);
    produces *p;
    ensures *p == 2u8;
}

int32 f(int32 n) {
    ensures result <= 1;
} by {
    step();
    branch {
        true => {
            step();
        }
        false => {
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: undefined behavior: read of a `_Bool` whose byte may not be 0 or 1
```
