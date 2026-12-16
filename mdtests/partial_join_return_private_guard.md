# A shared continuation cannot inherit a private guard

The first continuing arm knows `x == 1`. The other continuing arm
knows its negation. The shared proof must work for both.

```c filename=id.c
int id(int x, int y) { return x; }
```

```click
verifying "id.c";

int32 id(int32 x, int32 y) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 {
        if y == 2 {
            finish();
            close();
            close();
        } else {}
    } else {}
    have x == 1;
    close();
    close();
}
```

```expect
fail: could not establish `x == 1`
```
