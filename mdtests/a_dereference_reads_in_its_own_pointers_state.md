# A dereference reads in the state its pointer is bound at

`b` is `p` now, so `*(b + 0)` is 2 and differs from the entry value `a[0]`.

```c filename=p.c
void f(int *p) { p[0] = 2; }
```

```click
verifying "p.c";

predicate kept(a: int32*, b: int32*) { a[0] == *(b + 0) }

void f(int32* p) {
    owns p[0..1];
    requires p[0] == 1;
    ensures kept(old(p), p);
} by {
    step();
    step();
    have kept(old(p), p) by {
        reveal(kept(old(p), p));
        close();
    }
    close();
}
```

```expect
fail:could not establish `kept(old(p), p)`
```
