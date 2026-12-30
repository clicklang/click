# A loop passes a nested owner to calls that take and return it

`put` takes the owner and `get` hands it back, so no single call returns what
it took. The bytes belong to a resource folded in the one the loop holds, and
the function wrote one of them itself before the loop.

```c filename=a.c
struct owner { int x; int y; int z; };
void put(struct owner *o);
void get(struct owner *o);
int f(struct owner *a, int k) {
    a->y = 1;
    int i = 0;
    while (i < k) {
        put(a);
        get(a);
        i = i + 1;
    }
    return a->y == a->y;
}
```

```click
verifying "a.c";
resource inner(o: struct owner*) { owns *o; }
resource held(o: struct owner*) { owns inner(o); }
extern void put(struct owner* o) { consumes held(o); }
extern void get(struct owner* o) { produces held(o); }
int32 f(struct owner* a, int32 k) {
    owns *a;
    ensures result == 1;
} by {
    step();
    fold(inner(a));
    fold(held(a));
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns held(a);
        maintain by {
            step();
            step();
            step();
            close();
        }
    }
    unfold(held(a));
    unfold(inner(a));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
