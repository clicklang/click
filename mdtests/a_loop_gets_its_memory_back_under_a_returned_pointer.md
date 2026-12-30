# A loop gets its memory back under a returned pointer

`turn` takes `*a` and returns the same bytes under its result, which it says
is `a`. They are written there, so the next pass reads them.

```c filename=a.c
struct owner { int x; int y; int z; };
struct owner *turn(struct owner *o);
int f(struct owner *a, int k) {
    int s = 0;
    int i = 0;
    a->y = 1;
    while (i < k) {
        s = a->y;
        turn(a);
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "a.c";
extern struct owner* turn(struct owner* o) {
    consumes *o;
    produces *result;
    ensures result == o;
}
int32 f(struct owner* a, int32 k) {
    owns *a;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        owns *a;
        maintain by {
            step();
            step();
            step();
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
