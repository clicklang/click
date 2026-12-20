# A separation for a prefix cannot protect the next cell

```c filename=clear.c
void clear(int *p) {
    p[2] = 0;
}
```

```click
verifying "clear.c";

void clear(int *p) {
    owns p[0..3];
    requires separate(memory(p[0..2]), memory(p[2]));
    requires defined(p[2]);
    ensures p[2] == old(p[2]);
} by {
    step();
    have separate(statement(0).footprint, memory(p[0..2])) by {
        deduce(separate(memory(p[0..2]), memory(p[2])));
    }
    have p[2] == at(statement(0).entry, p[2]) by {
        close();
    }
}
```

```expect
fail: could not establish `p[2] == at(statement(0).entry, p[2])`
```
