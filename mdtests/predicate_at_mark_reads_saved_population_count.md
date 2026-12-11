# A predicate reads the population at the selected point

The two folds happen without a C step between them. After the second fold,
the current population is two and the predicate at the mark still sees one.

```c filename=first_ticket.c
void first_ticket(int32 *owner) {}
```

```click
authorized resource ticket(owner: int32*) {}

predicate empty(owner: int32*) {
    count(ticket(owner)) == 0
}

predicate observes_count(owner: int32*) {
    count(ticket(owner)) == 1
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
    have count(ticket(owner)) == 1 by close();
    mark one_ticket;
    fold(ticket(owner));
    have at(one_ticket, observes_count(owner)) by {
        reveal(at(one_ticket, observes_count(owner)));
        close();
    }
    have count(ticket(owner)) == 2 by close();
}
```

```expect
pass
```
