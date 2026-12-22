# A rewrite refuses a local that left scope

`i == n` was proved before the function returned. After the return the local
`i` no longer exists, so `rewrite` refuses the name, as `have` and `deduce` do.
It does not reuse the earlier fact because the text matches.

```c filename=copy.c
int copy(int n) {
    int i;
    i = n;
    return i;
}
```

```click
verifying "copy.c";

int32 copy(int32 n) {
    ensures result == n;
} by {
    step();
    step();
    have n == i by { close(); }
    step();
    have result == n by {
        rewrite(n, i);
        close();
    }
    close();
}
```

```expect
fail: unbound variable `i`
```
