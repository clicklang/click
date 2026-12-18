# An obtained witness stays inside the returned resource scope

```c filename=returned_witness_scope.c
int pick(int *p, int flag, int z) { return 5; }
```

```click
verifying "returned_witness_scope.c";

resource slot(p: int32*) {
    field x: int32;
    owns p[0..1];
    fact p[0] == x;
}

int32 pick(int32* p, int32 flag, int32 z) {
    requires exists (v: int32) { v == flag };
    owns r: slot(p);
    ensures result == 5;
} by {
    step();
    if z == 0 {
        with(r) {
            let k = obtain(exists (v: int32) { v == flag });
            if k == 0 { finish(); close(); } else {}
            have k != 0 by close();
        }
        if k == 1 { finish(); close(); } else {}
    } else {}
    close();
}
```

```expect
fail: unbound variable `k`
```
