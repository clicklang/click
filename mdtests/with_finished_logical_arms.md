# Contract proofs inside a resource scope

```c filename=scope.c
int inside(int *p, int x) { return x; }
int by_cases(int *p, int x) { return x; }
int implicit_exit(int *p, int x) { return x; }
```

```click
verifying "scope.c";

resource slot(p: int32*) {
    field tag: int32;
    owns p[0..1];
}

int32 inside(int32* p, int32 x) {
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        if x == 1 {
            finish();
            step();
            close();
        } else {
            finish();
            step();
            close();
        }
    }
}

int32 by_cases(int32* p, int32 x) {
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        cases {
            x == 1 => { finish(); step(); close(); }
            x != 1 => { finish(); step(); close(); }
        }
    }
}

int32 implicit_exit(int32* p, int32 x) {
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        if x == 1 { step(); } else { step(); }
    }
}
```

```expect
pass
```
