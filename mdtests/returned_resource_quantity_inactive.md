# Inactive bodies supply no quantity bound

Neither an inactive clause nor a child of an absent parent can establish a
bound on `n`. The caller can pass `-1` here.

```c filename=transfer.c
void carry(int *p, int n) { }
void caller(int *p, int n) { carry(p, n); }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*, n: int32) { owns n of cell(p); }
resource optional(p: int32*, n: int32) {
    if n > 0 { owns n of cell(p); }
}

void carry(int32* p, int32 n) {
    owns optional(p, n);
    owns 0 of bundle(p, n);
}
void caller(int32* p, int32 n) {
    requires n < 0;
    owns optional(p, n);
    owns 0 of bundle(p, n);
    ensures 0 <= n;
}
```

```expect
fail: `ensures 0 <= n` failed
```
