# A branch joins arms whose calls write different memory

Each arm calls `hide` on the two globals in its own order, so the first call of
one arm may write `a` and the first call of the other may write `b`. The arms
hold the same resources at the end, and the code after them runs once.

```c filename=arms.c
int a;
int b;
void hide(int *d);
int f(int c) {
    int r = 0;
    if (c) { hide(&a); hide(&b); } else { hide(&b); hide(&a); }
    r = r + 1;
    return r;
}
```

```click
verifying "arms.c" as file;
abstract resource stash(d: int32*);
extern void hide(int32* d) { consumes *d; produces stash(d); }

int32 f(int32 c) {
    consumes file::a;
    consumes file::b;
    produces stash(&file::a);
    produces stash(&file::b);
    ensures result == 1;
} by {
    step();
    step();
    branch {
        true => { step(); step(); }
        false => { step(); step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
