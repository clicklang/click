# A struct cleared by `memset` is folded

`memset` promises each byte `defined`. One step states that of all the bytes of
the struct, and the fold reads it.

```c filename=t.c
struct s { int a; int b; };
void *memset(void *p, int c, unsigned long n);
void *memcpy(void *d, const void *s, unsigned long n);
void f(struct s *s) { memset(s, 0, 8); }
```

```click
verifying "t.c";

resource ws(s: struct s*) {
    owns *s;
}

void f(struct s* s) {
    consumes uninitialized(*s);
    produces ws(s);
} by {
    step_until(function.exit);
    have forall (k: uint64) {
        0u64 <= k and k < 8u64 implies defined((s as (uint8*))[k])
    } by {
        close();
    }
    fold(ws(s));
    close();
}
```

```expect
pass
```
