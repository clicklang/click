# A call keeps a folded resource displaced from its argument

`g` takes only `one(a, 1)`. The caller also holds `gap(a + 1, 1)`, whose byte
lies two past the pointer it names. Finding the bytes the call left alone opens
`gap` from its arguments alone, with no program state.

```c filename=displaced.c
int g(unsigned char *a);
int f(unsigned char *a) { return g(a); }
```

```click
verifying "displaced.c";

resource one(p: uint8*, n: uint64) { owns p[0..n]; }
resource gap(p: uint8*, n: uint64) { owns (p + 2)[0..n]; }

extern int32 g(uint8* a) {
    owns one(a, 1u64);
    ensures result == 0;
}

int32 f(uint8* a) {
    owns one(a, 1u64);
    owns gap(a + 1, 1u64);
    owns a[2..3];
    ensures result == 0;
    ensures a[2] == old(a[2]);
} by { step_until(function.exit); close(); }
```

```expect
pass
```
