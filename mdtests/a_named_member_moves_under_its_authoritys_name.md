# A named member moves under its authority's name

The correct twins of `a_named_member_held_under_an_equal_name_is_not_spent_rejected.md`,
`a_named_member_is_given_under_its_authoritys_name_rejected.md` and
`a_named_member_is_taken_under_its_authoritys_name_rejected.md`. Each ticket is
written with the pointer its authority is written with, so the count follows it.
The equality of the pointers is not needed.

```c filename=pool.c
void take(int *pool) {}
void issue(int *pool, int *other) {}
void keep(int *pool, int *other) {}

void spend(int *p, int *q) {
    take(p);
}

void receive(int *p, int *q) {
    issue(p, q);
}

void lend(int *p) {
    keep(p, p);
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

void issue(int32* pool, int32* other) {
    owns authority(ticket(pool));
    requires pool == other;
    requires count(ticket(pool)) == 0;
    requires defined(count(ticket(pool)) + 1);
    produces member: ticket(pool);
    ensures count(ticket(pool)) == 1;
} by {
    let member = create(ticket(pool), { serial: 1 });
}

void keep(int32* pool, int32* other) {
    owns authority(ticket(pool));
    owns m: ticket(pool);
    requires count(ticket(pool)) == 1;
    ensures count(ticket(pool)) == 1;
}

void spend(int32* p, int32* q) {
    requires q == p;
    owns authority(ticket(p));
    consumes m: ticket(p);
    requires count(ticket(p)) == 1;
    ensures count(ticket(p)) == 0;
}

void receive(int32* p, int32* q) {
    owns authority(ticket(p));
    requires p == q;
    requires count(ticket(p)) == 0;
    requires defined(count(ticket(p)) + 1);
    produces member: ticket(p);
    ensures count(ticket(p)) == 1;
} by {
    let { member: member } = step(issue);
    step_until(function.exit);
    close();
}

void lend(int32* p) {
    owns authority(ticket(p));
    owns m: ticket(p);
    requires count(ticket(p)) == 1;
    ensures count(ticket(p)) == 1;
}
```

```expect
pass
```
