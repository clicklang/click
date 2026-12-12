# Preserve an interior read across a disjoint store

```c filename=clear.c
void clear(int *p, int *q) {
    *q = 0;
}
```

```click
verifying "clear.c";

void clear(int *p, int *q) {
    views p[0..2];
    owns *q;
    requires separate(memory(p[0..2]), memory(*q));
    requires defined(p[1]);
    ensures p[1] == old(p[1]);
} by {
    step();
    have separate(statement(0).footprint, memory(p[0..2])) by {
        deduce(separate(memory(p[0..2]), memory(*q)));
    }
    have defined(p[1]) by {
        preserve(memory(p[0..2]), statement(0));
    }
    have p[1] == at(statement(0).entry, p[1]) by {
        preserve(memory(p[0..2]), statement(0));
    }
}
```

```expect
pass
```
