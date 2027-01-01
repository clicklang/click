# A pointer to a list stays usable after it is moved into an abstract owner

`moves_in` says that `put` hands the list over as it is, so nothing is freed.

```c filename=t.c
struct node { struct node *next; int v; };
void put(struct node *p);
int f(struct node *p, struct node *q) {
    put(p);
    return p == q;
}
```
```click
verifying "t.c";

resource list(p: struct node*) {
    if p != 0 {
        owns allocation(p, sizeof(struct node));
        owns *p;
        owns list(p->next);
    }
}

abstract resource kept(p: struct node*);

extern void put(struct node* p) {
    moves_in list(p);
    produces kept(p);
    ensures p == 0 or viewable(p[0..1]);
}

int32 f(struct node* p, struct node* q) {
    consumes list(p);
    produces kept(p);
    views q[0..1];
    ensures 0 == 0;
} by {
    step();
    have viewable(q[0..1]) by { observe(q[0..1]); }
    have contains(memory(q[0..1]), memory((q as (uint8*))[0..1])) by { close(); }
    have viewable((q as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(q[0..1]), memory((q as (uint8*))[0..1]))); close(); }
    have p == 0 or viewable((p as (uint8*))[0..1]) by {
        if p == 0 { close(); } else {
            have viewable(p[0..1]) by { close(); }
            have contains(memory(p[0..1]), memory((p as (uint8*))[0..1])) by { close(); }
            have viewable((p as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(p[0..1]), memory((p as (uint8*))[0..1]))); close(); }
            close();
        }
    }
    step_until(function.exit);
    close();
}
```
```expect
pass
```
