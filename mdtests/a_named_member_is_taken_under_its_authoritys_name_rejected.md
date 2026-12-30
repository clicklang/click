# A named member is taken under its authority's name

`keep` takes a ticket of the pool `b` and leaves the count of the pool `a` alone.
Called with one pool for both, it takes one of that pool's tickets, so the caller
would count 0 tickets beside `keep`'s `ensures` of 1.

```c filename=pool.c
void keep(int *a, int *b) {}

void f(int *p) {
    keep(p, p);
}
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }

verifying "pool.c";

void keep(int32* a, int32* b) {
    owns authority(ticket(a));
    consumes m: ticket(b);
    requires count(ticket(a)) == 1;
    ensures count(ticket(a)) == 1;
}

void f(int32* p) {
    owns authority(ticket(p));
    consumes m: ticket(p);
    requires count(ticket(p)) == 1;
    ensures false;
}
```

```expect
fail: helper contract needs conserved owns resources, a checked consumes/produces effect, or a supported unit exchange
```
