# A whole iterated clause is not formed over unwritten elements

Both guards say the clause holds its element, and nothing wrote either one.
[iterated_ownership_fold_fresh_heap_map.md](iterated_ownership_fold_fresh_heap_map.md)
forms the clause over written elements.

```c filename=t.c
int f(void) {
    int data[2];
    int occupied[2];
    occupied[0] = 0;
    occupied[1] = 0;
    return 0;
}
```

```click
resource arena(data: int32*, occupied: int32*, n: int32) {
    owns occupied[0..n];
    forall (k: int32) where 0 <= k and k < n {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

verifying "t.c";

int32 f() {
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    have forall (k: int32) { 0 <= k and k < 2 implies occupied[k] == 0 } by {
        intro() {
            intro() {
                if k == 0 {
                    rewrite(k, 0);
                    close();
                } else {
                    have k == 1;
                    rewrite(k, 1);
                    close();
                }
            }
        }
    }
    fold(arena(data, occupied, 2)[..]);
    unfold(arena(data, occupied, 2)[..]);
    step_until(function.exit);
    close();
}
```

```expect
fail: the elements are held as initialized memory
```
