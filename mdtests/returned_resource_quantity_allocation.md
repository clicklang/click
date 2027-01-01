# One returned bundle cannot duplicate the right to free a block

An allocation is an exclusive right even though its representation is a token.

```c filename=transfer.c
extern void grant(int *p, int n);
void use(int *p, int n) { grant(p, n); }
```

```click
verifying "transfer.c";
resource cell(p: int32*) { owns allocation(p, 4); }
resource bundle(p: int32*, n: int32) { owns n of cell(p); }

extern void grant(int32* p, int32 n) {
    produces bundle(p, n);
}
void use(int32* p, int32 n) {
    requires n == 2;
    produces bundle(p, n);
}
```

```expect
fail: could not expand ensured composite resources after call
```
