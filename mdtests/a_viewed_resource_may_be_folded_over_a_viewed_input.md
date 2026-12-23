# A viewed resource may be folded over a viewed input

`mid` only views `*p`, so a borrow keeps the cell unchanged while `cursor(p)`
holds it. Its caller owns both cells and lends the first one.

```c filename=main.c
int both(int *p, int *q) { int a = *p; *q = a + 1; return *p; }
int mid(int *p, int *q) { return both(p, q); }
int use(int *p, int *q) { int r = mid(p, q); return r; }
```

```click
resource cursor(p: int32*) { views *p; }
verifying "main.c";
int32 both(int32* p, int32* q) {
    requires *p == 0;
    views cursor(p);
    owns *q;
    ensures result == 0;
} by {
    unfold(cursor(p));
    step_until(function.exit);
    close();
}
int32 mid(int32* p, int32* q) {
    requires *p == 0;
    views *p;
    owns *q;
    ensures result == 0;
} by {
    fold(cursor(p));
    step_until(function.exit);
    close();
}
int32 use(int32* p, int32* q) {
    requires *p == 0;
    owns *p;
    owns *q;
    ensures result == 0;
}
```

```expect
pass
```
