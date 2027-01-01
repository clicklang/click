# Ordinary helpers transfer a member through a named resource

The bounds on `used` make the subtraction defined when opening the packet.
Only the caller can change the number of tickets. The two helpers exchange
one ticket for a packet and back without borrowing its authority.

```c filename=transfer.c
void pack(void *p) {}
void take(void *p) {}
void handoff(void *p) {
    pack(p);
    take(p);
}
void visit(void *p) { handoff(p); }
```

```click
verifying "transfer.c";

authorized resource ticket(p: void*) {}

resource packet(p: void*) {
    field used: int32;
    fact 0 <= used;
    fact used <= 1;
    owns (1 - used) of ticket(p);
}

void pack(void* p) {
    consumes ticket(p);
    produces s: packet(p);
    ensures s.used == 0;
} by {
    let s = fold(packet(p), { used: 0 });
    step_until(function.exit);
    close();
}

void take(void* p) {
    consumes s: packet(p);
    requires s.used == 0;
    produces ticket(p);
} by {
    let { used: k } = unfold(s);
    have 1 - k == 1;
    step_until(function.exit);
    close();
}

void handoff(void* p) {
    owns ticket(p);
} by {
    let { s: a } = step(pack);
    step(take, { s: a });
    step_until(function.exit);
    close();
}

void visit(void* p) {
    owns authority(ticket(p));
    requires count(ticket(p)) == 0;
    ensures count(ticket(p)) == 0;
} by {
    create(ticket(p));
    step(handoff);
    have count(ticket(p)) == 1;
    destroy(ticket(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
