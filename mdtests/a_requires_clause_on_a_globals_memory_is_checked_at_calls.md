# A `requires` clause on a global's memory is checked at calls

The caller passes the global itself, so the callee's separation requirement is
false.

```c filename=main.c
static int hidden;

int set(int *out) {
    *out = 1;
    return 1;
}

int run(void) { return set(&hidden); }
```

```click
verifying "main.c";

int32 set(int32* out) {
    owns *out;
    requires separate(memory(*out), memory(hidden));
    ensures result == 1;
}

int32 run() {
    owns hidden;
    ensures result == 1;
}
```

```expect
fail: `separate(memory((&"main.c"::static(0))[0..1]), memory((&hidden)[0..1]))`
```
