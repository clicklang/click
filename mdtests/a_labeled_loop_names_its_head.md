# A labeled loop names its head

A loop proof labeled `L` names its head as `L.head`, the same point as
`loop(0).head`: inside `maintain` the start of the pass being checked,
after the loop the state the exit left from.

```c filename=drain.c
int drain(int n) {
    while (n > 0) {
        n = n - 1;
    }
    return n;
}
```

```click
verifying "drain.c";
int32 drain(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop L {
        decreases n;
        invariant n >= 0;
        maintain by {
            have at(L.head, n) > 0 by close();
            step();
        }
    }
    have at(L.head, n) >= 0 by close();
}
```

```expect
pass
```
