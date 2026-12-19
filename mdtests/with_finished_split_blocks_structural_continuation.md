# A finished resource scope blocks a structural continuation

```c filename=scope.c
int id(int *p, int x) { return x; }
```

```click
verifying "scope.c";

resource slot(p: int32*) {
    field tag: int32;
    owns p[0..1];
}

int32 id(int32* p, int32 x) {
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
    branch {
        true => {}
        false => {}
    }
}
```

```expect
fail: no `if` arm reaches the continuation
```
