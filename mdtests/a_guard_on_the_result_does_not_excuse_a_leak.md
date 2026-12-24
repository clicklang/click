# A clause guarded on the result does not excuse a leak

`make` returns its second allocation and drops the first. Its clauses hold only
when `result != 0`, but the first block is live at that return either way.

```c filename=a_guard_on_the_result_does_not_excuse_a_leak.c
int32* make() {
    int32* z = malloc(4);
    if (z == 0) { return 0; }
    int32* p = malloc(4);
    return p;
}
```

```click
verifying "a_guard_on_the_result_does_not_excuse_a_leak.c";

int32* make() {
    if result != 0 {
        allocates(result, 4);
        produces uninitialized(result[0..1]);
    }
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
