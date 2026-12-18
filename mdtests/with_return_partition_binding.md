# A returned scope opens before a nested unfold supplies a guard

```c filename=return_resource_binding.c
int twice(int *p, int *q, int z) { return 5; }
int pick(int *p, int *q, int z) { return 5; }
```

```click
verifying "return_resource_binding.c";

resource slot(p: int32*) {
    field x: int32;
    owns p[0..1];
    fact p[0] == x;
}

int32 pick(int32* p, int32* q, int32 z) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            let { x: k } = unfold(s);
            if k == 0 { finish(); fold(s); close(); } else {}
            have k != 0 by close();
            fold(s);
        }
    } else {}
    close();
}

int32 twice(int32* p, int32* q, int32 z) {
    owns r: slot(p);
    owns s: slot(q);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            let { x: k } = unfold(s);
            if k == 0 { finish(); fold(s); close(); } else {}
            fold(s);
        }
        with(s) {
            let { x: k } = unfold(r);
            if k == 1 { finish(); fold(r); close(); } else {}
            have k != 1 by close();
            fold(r);
        }
    } else {}
    close();
}
```

```expect
pass
```
