# A call supplies an empty range only where an object can end

Whoever holds `views p[a..a]` may use that `a` elements fit in an object. No
caller has to hold an empty range, so the call has to show that bound. It is
false here, and with it `run` could claim any result.

```c filename=empty.c
void look(int *p, unsigned long a) {}
int run(void) {
    look(0, 18446744073709551615UL);
    return 1;
}
```

```click
verifying "empty.c";

void look(int32 *p, uint64 a) {
    views p[a..a];
    ensures a <= 2305843009213693951u64;
}

int32 run() {
    ensures result == 2;
}
```

```expect
fail: cannot supply `views NULL[18446744073709551615u64..18446744073709551615u64]` at this call
```
