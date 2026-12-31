# `container_of` with a stated position

The step back leaves the member, so the contract states that it stays in the enclosing object. A caller that holds the object shows it.

```c filename=container_of_with_a_stated_position.c
struct link { struct link *next; };
struct item { long key; struct link link; };
long key(struct link *n) {
    struct item *it = (struct item *)(void *)((char *)(void *)n - 8);
    return it == it;
}

long first(struct item *it) {
    return key(&it->link);
}
```

```click
verifying "container_of_with_a_stated_position.c";

int64 key(struct link* n) {
    requires defined((n as (uint8*)) - 8);
    ensures result == 1;
}

int64 first(struct item* it) {
    owns *it;
    ensures result == 1;
}
```

```expect
pass
```
