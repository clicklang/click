# An implicit return in each case leaves no continuation outside the scope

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
        cases {
            x == 1 => { step(); }
            x != 1 => { step(); }
        }
    }
    close();
}
```

```expect
fail: no `cases` arm reaches the continuation
```
