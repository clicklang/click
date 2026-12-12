# Preserve uses an exact containment fact for symbolic bounds

```c filename=clear.c
void clear(int *p, int *q, int n) {
    *q = 0;
}
```

```click
verifying "clear.c";
import click::separation;

void clear(int *p, int *q, int n) {
    requires 2 <= n;
    views p[0..n];
    owns *q;
    requires separate(memory(p[0..n]), memory(*q));
    requires defined(p[1]);
    ensures p[1] == old(p[1]);
} by {
    have contains(memory(p[0..n]), memory(p[1])) by {
        apply(separation::contains_element(p, 0, n, 1));
    }
    step();
    have separate(statement(0).footprint, memory(p[0..n])) by {
        deduce(separate(memory(p[0..n]), memory(*q)));
    }
    have defined(p[1]) by {
        preserve(memory(p[0..n]), statement(0));
    }
    have p[1] == at(statement(0).entry, p[1]) by {
        preserve(memory(p[0..n]), statement(0));
    }
}
```

```expect
pass
```
