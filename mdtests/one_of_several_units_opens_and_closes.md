# one of several units opens and closes

Opening one unit of `3 of r(0)` leaves the other two held.

```c filename=one_of_several_units_opens_and_closes.c
int32 f() {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "one_of_several_units_opens_and_closes.c";

int32 f() {
    owns 3 of r(0);
    ensures result == 0;
} by {
    unfold(r(0));
    fold(r(0));
    step();
    close();
}
```

```expect
pass
```
