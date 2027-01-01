# A cursor is compared with a live sentinel

The invariant says that the cursor is live. The view says it of `end`.

```c filename=t.c
void walk(int *p, int *end) {
    while (p != end) {
        p = end;
    }
}
```

```click
verifying "t.c";

function left(p: int32*, end: int32*) -> int32 { if address(p) == address(end) { 0 } else { 1 } }

void walk(int32* p, int32* end) {
    views p[0..1];
    views end[0..1];
    ensures true;
} by {
    loop {
        invariant viewable(p[0..1]);
        decreases left(p, end);
        maintain by {
            have left(p, end) == 1 by {
                reveal(left(p, end));
                rewrite(left(p, end), if address(p) == address(end) { 0 } else { 1 });
                deduce(address(p) != address(end));
            }
            step();
            have left(p, end) == 0 by { reveal(left(p, end)); }
        }
    }
}
```

```expect
pass
```
