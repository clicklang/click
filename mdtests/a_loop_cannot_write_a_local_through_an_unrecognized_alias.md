# A loop cannot write a local through an unrecognized alias

`a` equals `&x` only by the contract of `same`. The loop head does not see that
`x` escaped, so it used to keep `x == 1` although the body writes 7 through `a`,
and the false contract verified: `f` returns 7.

```c filename=a_loop_cannot_write_a_local_through_an_unrecognized_alias.c
int32* same(int32* p) {
    return p;
}

int32 f() {
    int32 x = 1;
    int32* a = same(&x);
    int32 i = 0;
    while (i < 2) {
        *a = 7;
        i = i + 1;
    }
    return x;
}
```

```click
verifying "a_loop_cannot_write_a_local_through_an_unrecognized_alias.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant i >= 0 and i <= 2;
        decreases 2 - i;
    }
}
```

```expect
fail: the loop body writes the local `x` through a pointer
```
