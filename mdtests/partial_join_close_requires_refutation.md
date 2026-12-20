# A returned arm must prove its contradiction before leaving the join

The first arm can prove the postcondition, but it cannot prove `false`.
Only `x` is known positive.

```c filename=claims.c
int id(int x, int y) { return x; }
```

```click
verifying "claims.c";
int32 id(int32 x, int32 y) {
    requires x > 0;
    ensures result == x;
} by {
    step();
    if x <= 0 or y <= 0 {
        have false by close();
        close();
    } else {}
    have result == x;
    close();
}
```

```expect
fail: could not establish `false`
```
