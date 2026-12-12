# An earlier read of a stored pointer raises at its point

`f` stores `make()`'s result in `h->p`, frees it through `h->p`, and then
stores `q` in `h->p`. At the exit `h->p` is `q`, so the pointer the call
returned is only the earlier read `at(statement(0).exit, h->p)`. That read is
named by the point it was taken at; the fact relating it to the call's result
lowers to the fact the proof state holds.

The free alone does not change `h->p`'s own cell, so without the last store
the earlier read would be the same term as the read at the exit.

```c filename=earlier_read.c
struct holder { int32* p; };
int32* make(void);
void f(struct holder* h, int32* q) {
    h->p = make();
    free(h->p);
    h->p = q;
}
```

```click
extern int32* make() {
    produces allocation(result, 8);
    produces result[0..2];
    ensures result[0] == 7;
}
verifying "earlier_read.c";
void f(struct holder* h, int32* q) {
    owns h->p;
} by {
    step();
    have statement(0).call(make, 0).result[0] == 7 by {
        close();
    }
    step_until(function.exit);
    have at(statement(0).exit, h->p) == statement(0).call(make, 0).result by {
        close();
    }
}
```

```expect
pass
```
