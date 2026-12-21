# Two pointers loaded from different fields can be strictly ordered

For a two-byte array, let p point to the first byte and end to the second.
The function returns one. Both displacements from the respective loads
are zero, so comparing only displacements would prove the false claim.

```c filename=loaded.c
struct limits { unsigned char *p; unsigned char *end; };
int loaded(struct limits *s) { return s->p < s->end; }
```

```click
verifying "loaded.c";
int32 loaded(struct limits* s) {
    views s->p;
    views s->end;
    requires same_allocation(s->p, s->end);
    ensures result == 0;
}
```

```expect
fail: ensures result == 0
```
