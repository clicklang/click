# A predicate reads the population at the selected point

The proof records a mark before creating the first ticket. The predicate
at that mark still sees an empty population after the creation. Two more
marks record different populations without a C step between them.

```c filename=first_ticket.c
void first_ticket(int32 *owner) {}
```

```click
authorized resource ticket(owner: int32*) {}

predicate empty(owner: int32*) {
    count(ticket(owner)) == 0
}

predicate observes_count(owner: int32*) {
    count(ticket(owner)) == count(ticket(owner))
}

verifying "first_ticket.c";
void first_ticket(int32* owner) {
    owns authority(ticket(owner));
    requires empty(owner);
    requires count(ticket(owner)) == 0;
    produces 2 of ticket(owner);
} by {
    mark before;
    have at(before, empty(owner)) by {
        reveal(at(before, empty(owner)));
        close();
    }
    fold(ticket(owner));
    have at(before, empty(owner)) by close();
    have 0 < count(ticket(owner)) by close();
    mark one_ticket;
    have at(one_ticket, observes_count(owner)) by {
        reveal(at(one_ticket, observes_count(owner)));
        close();
    }
    fold(ticket(owner));
    mark two_tickets;
    have at(one_ticket, observes_count(owner)) by close();
}
```

```expect
pass
```
