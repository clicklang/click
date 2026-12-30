# A named member held under an equal name is not spent

`f` holds its ticket as `ticket(q)`. The equality with `p` lets `take(p)` take it,
but the caller counts tickets by the name `p`, so its count would stay 1 beside
`take`'s `ensures` of 0, and `f` would prove `false`.

```c filename=pool.c
void take(int *pool) {}

void f(int *p, int *q) {
    take(p);
}
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }

verifying "pool.c";

void take(int32* pool) {
    owns authority(ticket(pool));
    consumes m: ticket(pool);
    requires count(ticket(pool)) == 1;
    ensures count(ticket(pool)) == 0;
} by {
    destroy(m);
}

void f(int32* p, int32* q) {
    requires q == p;
    owns authority(ticket(p));
    consumes m: ticket(q);
    requires count(ticket(p)) == 1;
    ensures false;
}
```

```expect
fail: named helper consumption refused
```
