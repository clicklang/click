# A predicate that reads through a loaded pointer ends at a store

`P(p)` reads the block `p[0]` points to. The store to `x` writes that block
and not the one `p` points to, so the earlier fact says nothing about now.

```c filename=p.c
int pp(int **p) {
    int x = 7;
    p[0] = &x;
    x = 1;
    p[0] = 0;
    return x;
}
```

```click
verifying "p.c";

predicate P(p: int32**) { p[0][0] == 7 }

int32 pp(int32** p) {
    owns p[0..1];
    ensures result == 1;
} by {
    step();
    step();
    step();
    have P(p) by {
        reveal(P(p));
        close();
    }
    step();
    have P(p) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail:could not establish `P(p)`
```
