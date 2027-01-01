# A cursor is compared with the end of its array

The end of an array is not live. The contract and the invariant say that the cursor and
the end are in one object.

```c filename=t.c
void walk(int *p, int *end) {
    while (p != end) {
        p = end;
    }
}

void all(int *a, int n) {
    walk(a, a + n);
}
```

```click
verifying "t.c";

function left(p: int32*, end: int32*) -> int32 { if address(p) == address(end) { 0 } else { 1 } }

void walk(int32* p, int32* end) {
    requires same_allocation(p, end);
    ensures true;
} by {
    loop {
        invariant same_allocation(p, end);
        decreases left(p, end);
        maintain by {
            have left(p, end) == 1 by {
                reveal(left(p, end));
                rewrite(left(p, end), if address(p) == address(end) { 0 } else { 1 });
                deduce(address(p) != address(end));
            }
            step();
            have same_allocation(p, end) by { close(); }
            have left(p, end) == 0 by { reveal(left(p, end)); }
        }
    }
}

void all(int32* a, int32 n) {
    requires a != 0;
    requires 0 <= n;
    views a[0..n];
    ensures true;
}
```

```expect
pass
```
