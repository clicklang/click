# An undecided `break` skips the rest of the pass

With `p` nonzero the first pass breaks before the addition.

```c filename=an_undecided_break_skips_the_rest_of_the_pass.c
int32 for_break(int32 p) {
    int32 s = 0;
    for (int32 i = 0; i < 2; i++) {
        if (p != 0) break;
        s = s + 1;
    }
    return s;
}
```

```click
verifying "an_undecided_break_skips_the_rest_of_the_pass.c";

int32 for_break(int32 p) {
    ensures p != 0 implies result == 1;
}
```

```expect
fail: failed for
```
