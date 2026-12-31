# A pointer match can select an owned cell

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
    requires route(flag) == Route::First;
    consumes cell((match route(flag) { Route::First => p, Route::Second => q }));
    produces cell(p);
    ensures *p == 7;
} by {
    have (match route(flag) { Route::First => p, Route::Second => q }) == p;
    unfold(cell(p));
    step();
    fold(cell(p));
    step();
    close();
}
```

```expect
pass
```
