# A new node is compared with a list head after a split on null

`list(h)` says `h` is null or a node the function owns. Each arm shows one of them.

```c filename=t.c
struct node { int v; struct node *next; };
struct node *make(void);
int f(struct node *h) {
    struct node *n = make();
    int r = 0;
    if (h == n) {
        r = 1;
    }
    free(n);
    return r;
}
```

```click
verifying "t.c";

resource list(n: struct node*) {
    if n != 0 {
        owns allocation(n, sizeof(struct node));
        owns *n;
        owns list(n->next);
    }
}

extern struct node* make() {
    allocates(result, sizeof(struct node));
    produces *result;
    ensures result != 0;
}

int32 f(struct node* h) {
    owns list(h);
    ensures result == 0;
} by {
    if h == 0 {
        step_until(function.exit);
    } else {
        unfold(list(h));
        step_until(statement(2).entry);
        have viewable(*h) by { observe(*h); }
        have contains(memory(*h), memory((h as (uint8*))[0..1])) by { close(); }
        have viewable((h as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(*h), memory((h as (uint8*))[0..1]))); close(); }
        have viewable(*n) by { observe(*n); }
        have contains(memory(*n), memory((n as (uint8*))[0..1])) by { close(); }
        have viewable((n as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(*n), memory((n as (uint8*))[0..1]))); close(); }
        branch {
            true => { step(); }
            false => { }
        }
        step_until(function.exit);
        fold(list(h));
    }
}
```

```expect
pass
```
