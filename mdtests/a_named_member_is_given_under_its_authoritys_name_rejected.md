# A named member is given under its authority's name

`issue` creates a ticket of `a` and gives it as a ticket of `b`, which is equal.
The caller, which counts by the name `a`, would not count the new ticket, and
`issue`'s `ensures` says that it is counted.

```c filename=pool.c
void issue(int *a, int *b) {}

void f(int *p, int *q) {
    issue(p, q);
}
```

```click
authorized resource ticket(pool: int32*) { field serial: int32; }

verifying "pool.c";

void issue(int32* a, int32* b) {
    owns authority(ticket(a));
    requires a == b;
    requires count(ticket(a)) == 0;
    requires defined(count(ticket(a)) + 1);
    produces member: ticket(b);
    ensures count(ticket(a)) == 1;
} by {
    let member = create(ticket(a), { serial: 1 });
}

void f(int32* p, int32* q) {
    owns authority(ticket(p));
    requires p == q;
    requires count(ticket(p)) == 0;
    requires defined(count(ticket(p)) + 1);
    produces member: ticket(q);
    ensures false;
} by {
    let { member: member } = step(issue);
    step_until(function.exit);
    close();
}
```

```expect
fail: helper contract needs conserved owns resources, a checked consumes/produces effect, or a supported unit exchange
```
