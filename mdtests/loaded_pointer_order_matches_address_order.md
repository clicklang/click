# Two positions in the same allocation follow their address order

The two fields can point into different parts of the input. Each outcome
must agree with the ordering of the full addresses.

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
    ensures result == 1 implies (s->p as uint64) < (s->end as uint64);
    ensures result == 0 implies not ((s->p as uint64) < (s->end as uint64));
}
```

```expect
pass
```
