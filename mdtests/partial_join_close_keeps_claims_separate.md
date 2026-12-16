# Closing one case narrows only the current claim

The remaining case of the first claim knows `x != 1`. The second
claim still needs a proof for every input, including `x == 1`.

```c filename=claims.c
int id(int x) { return x; }
```

```click
verifying "claims.c";
int32 id(int32 x) {
    ensures result == x;
    ensures x != 1;
} by {
    step();
    if x == 1 { close(); } else {}
    have x != 1;
    close();
}
```

```expect
fail: ensures x != 1
```
