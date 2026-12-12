# An owned resource can be opened at function exit using the result

```c filename=with_owned_at_return.c
int32* identity(int32* p) { return p; }
```

```click
verifying "with_owned_at_return.c";

resource cell(p: int32*) {
    owns *p;
    fact *p >= 0;
}

int32* identity(int32* p) {
    owns cell(p);
    ensures *result >= 0;
} by {
    step_until(function.exit);
    with(cell(result)) {
        have *result >= 0 by close();
    }
    close();
}
```

```expect
pass
```
