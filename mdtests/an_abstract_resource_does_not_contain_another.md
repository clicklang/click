# An abstract resource does not contain another

`f` holds `box(c)` beside `box(d)`, so the two are separate. A call that puts one
inside the other would make `box(d)` separate from itself.

```c filename=a.c
int mv(int c, int d);
int f(int c, int d) { mv(c, d); return 0; }
```

```click
verifying "a.c";

abstract resource box(c: int32);
extern int32 mv(int32 c, int32 d) {
    owns box(c);
    consumes box(d);
    ensures contains(box(c), box(d));
}
int32 f(int32 c, int32 d) {
    owns box(c);
    consumes box(d);
    ensures separate(box(d), box(d));
} by {
    have separate(box(c), box(d)) by close();
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: `box` names no memory, so it cannot contain this resource
```
