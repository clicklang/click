# A loop may not get its memory back unwritten

`turn` returns the bytes of `*a` unwritten, under a pointer it says is `a`. The
next pass would read them.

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
    produces uninitialized(*result);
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
fail: the body path does not reach the loop-head state
```
