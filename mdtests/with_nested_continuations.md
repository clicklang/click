# A private exit restores each enclosing resource

The continuing path can reuse each resource as soon as its scope ends.
The private path owes both resources without running those continuations.

```c filename=nested_continuations.c
int nested(int *p, int *q, int x) { return x; }
int middle(int *p, int *q, int x) { return x; }
int wide(int *p, int *q, int x) { return x; }
int again(int *p, int *q, int x) { return x; }
```

```click
verifying "nested_continuations.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 nested(int32* p, int32* q, int32 x) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == x;
} by {
    with(r) {
        with(s) {
            if x == 0 { step(); } else {}
            have x != 0 by close();
        }
        with(s) { have x != 0 by close(); }
    }
    with(r) { have x != 0 by close(); }
    step();
}

int32 middle(int32* p, int32* q, int32 x) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == x;
} by {
    with(r) {
        with(s) {
            if x != 0 {} else { finish(); step(); }
        }
        have x != 0 by close();
        step();
    }
}

int32 wide(int32* p, int32* q, int32 x) {
    requires x == 0 or x == 1 or x == 2;
    owns r: slot(p);
    owns s: slot(q);
    ensures result == x;
} by {
    with(r) {
        with(s) {
            cases {
                x == 0 => {}
                x == 1 => { step(); }
                x == 2 => { step(); }
            }
        }
        have x == 0 by close();
    }
    with(r) { have x == 0 by close(); }
    step();
}

int32 again(int32* p, int32* q, int32 x) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == x;
} by {
    with(r) {
        with(s) { if x == 0 { step(); } else {} }
        with(s) { if x == 1 { step(); } else {} }
    }
    with(r) { have x != 0 by close(); }
    step();
}
```

```expect
pass
```
