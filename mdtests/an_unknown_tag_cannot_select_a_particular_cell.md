# An unknown tag cannot select a particular cell

```c filename=pick.c
void stamp(int* p, int* q, int flag) { *p = 7; }
```

```click
verifying "pick.c";

spec enum Route { First, Second }

function route(flag: int32) -> Route {
    if flag == 0 { Route::First } else { Route::Second }
}

resource cell(p: int32*) { owns *p; }

void stamp(int32* p, int32* q, int32 flag) {
    consumes cell((match route(flag) { Route::First => p, Route::Second => q }));
    produces cell(p);
    ensures *p == 7;
} by {
    unfold(cell(p));
    step();
    fold(cell(p));
    step();
    close();
}
```

```expect
fail: missing resource fact `owns cell(p)`
```
