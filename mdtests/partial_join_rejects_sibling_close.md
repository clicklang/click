# Finishing one returned arm leaves its sibling at the join

The first arm owns both claims. Its sibling cannot close either claim for the continuation.

```c filename=id.c
int id(int x) { return x; }
```

```click
verifying "id.c";
int32 id(int32 x) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 { finish(); close(); } else { close(); }
    close();
}
```

```expect
fail: this joining arm has no goal for `close()`
```
