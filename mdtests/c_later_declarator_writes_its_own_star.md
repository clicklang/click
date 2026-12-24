# every declarator writes its own pointer star

Each `*` belongs to one declarator, so both members here are pointers and the
struct holds two of them.

```c filename=c_later_declarator_writes_its_own_star.c
struct node { int *first, *second; int count; };

static int *head, *tail;

int size(void) {
    return sizeof(struct node);
}

int shared(void) {
    static int cell;
    int same = 0;
    for (int *p = &cell, *q = p; p != 0; p = 0)
        same = p == q;
    return same;
}
```

```click
verifying "c_later_declarator_writes_its_own_star.c";

int size() { ensures result == 24; }
int shared() { ensures result == 1; }
```

```expect
pass
```
