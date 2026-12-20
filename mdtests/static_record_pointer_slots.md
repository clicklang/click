# Static pointer slots retain the declared struct and union targets

```c filename=slot.c
union item { int key; long stamp; };
union item *saved;
struct node { long stamp; int key; };
int stash(struct node *p) {
    static struct node *slot;
    slot = p;
    return slot->key;
}

union item *save(union item *p) {
    saved = p;
    return saved;
}
```

```click
verifying "slot.c" as unit;

int32 stash(struct node *p) {
    owns unit::stash::slot;
    views p->key;
    ensures unit::stash::slot == p;
    ensures result == p->key;
}

union item *save(union item *p) {
    owns saved;
    ensures saved == p;
    ensures result == p;
}
```

```expect
pass
```
