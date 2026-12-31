# A conditional output may overlap a retained integer

When `n` is one the offer would give the caller a second owner of `*p`.
Putting the counted member one level below the guard still leaves its
footprint unproved.

```c filename=transfer.c
extern void grant(int *p, int n);
void use(int *p, int n) { grant(p, n); }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns *p; }
resource pack(p: int32*, n: int32) { owns n of cell(p); }
resource bundle(p: int32*, n: int32) {
    if n == 1 { owns pack(p, n); }
}

extern void grant(int32* p, int32 n) {
    produces bundle(p, n);
}
void use(int32* p, int32 n) {
    requires n >= 0;
    owns *p;
    produces bundle(p, n);
}
```

```expect
fail: could not expand ensured composite resources after call
```
