# A view of an array says nothing of the member after it, 2 GiB on

`n->w` ends exactly 2^31 bytes after `n->z` starts. That end does not fit an
`int32`; read as a negative number it lies below the end of every range.

```c filename=run.c
struct b { int x; int z[536870911]; int w; int v[2]; };
int f(struct b *n) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* n) {
    views n->z[0..1];
    ensures defined(&n->w);
}
```

```expect
fail: ensures defined(&(n->w))
```
