# Pointer history removal: integer-address congruence reduction

```c filename=packed.c
struct node { unsigned long word; unsigned long tag; };
void update(struct node *q) { q->tag = 1; }
struct node *caller(struct node *p, struct node *q, struct node *parent) {
    update(q);
    return (struct node *)(p->word & ~3);
}
```

```click
verifying "packed.c";
void update(struct node *q) { owns q->tag; } by { step(); step(); close(); }
struct node *caller(struct node *p, struct node *q, struct node *parent) {
    owns p->word;
    owns q->tag;
    requires ((p->word & ~3) as (struct node *)) == parent;
    requires separate(memory(p->word), memory(q->tag));
    ensures result == parent;
} by {
    step();
    have separate(statement(0).footprint, memory(p->word)) by {
        deduce(separate(memory(p->word), memory(q->tag)));
    }
    have p->word == at(statement(0).entry, p->word) by {
        preserve(memory(p->word), statement(0));
    }
    have *((&p->word) as (int32 **)) == at(statement(0).entry, *((&p->word) as (int32 **))) by {
        preserve(memory(p->word), statement(0));
    }
    have ((p->word & ~3) as (struct node *)) == parent by {
        rewrite(p->word, at(statement(0).entry, p->word));
        close();
    }
    step();
    close();
}
```

```expect
pass
```
