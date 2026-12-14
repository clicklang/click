# C string literals can share a suffix

The implementation may share storage between a string and a suffix, so pointer equality
between two occurrences cannot decide either way.

```c filename=overlapping_string_literals_undecided.c
int32 overlapping_string_literals_undecided() {
    uint8* first = "hello";
    uint8* second = "ello";
    if (first + 1 == second) {
        return 1;
    }
    return 0;
}
```

```click
target "x86_64-unknown-linux-gnu";
mode "kernel";
verifying "overlapping_string_literals_undecided.c";

int32 overlapping_string_literals_undecided() {
    ensures result == 0;
}
```

```expect
fail: unclosed goal
```
