# The next return split uses the preceding block's locals and resources

The two private arms each prove both claims. The second split sees the
witness bound after the first join. The resource is unfolded before the
second split, so each exit from that split must put it back.

```c filename=block.c
int id(int x, int y) { return x; }
```

```click
verifying "block.c";

resource cell() { field model: int32; }

int32 id(int32 x, int32 y) {
    owns r: cell();
    requires exists (v: int32) { v == x };
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 {
        unfold(r);
        if y == 2 {
            finish();
            fold(r);
            close();
            close();
        } else {}
        fold(r);
        with(r) { have result == x; }
    } else {
        observe(r);
    }
    let k = obtain(exists (v: int32) { v == x });
    have k == x;
    unfold(r);
    if k == 2 {
        if y == 3 {
            finish();
            fold(r);
            close();
            close();
        } else {}
    } else {}
    fold(r);
    have result == k;
    close();
    close();
}
```

```expect
pass
```
