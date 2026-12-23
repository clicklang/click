# A `let` alias of a pointer reads in that pointer's state

`c` aliases `b`, which is bound to `p` at entry, so `c[0]` is the entry value.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate was_one(a: int32*, b: int32*) { let c = b; c[0] == 1 and a[0] == 2 }

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures was_one(p, old(p));
} by {
    step();
    step();
    have was_one(p, old(p)) by {
        reveal(was_one(p, old(p)));
        close();
    }
    close();
}
```

```expect
pass
```
