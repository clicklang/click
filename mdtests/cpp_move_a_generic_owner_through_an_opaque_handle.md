# Move a generic owner through an opaque handle in C++

The caller spends the cell at the first call and recovers it at the second
call. The two transfer clauses preserve its contents. Between calls the
caller has the handle alone.

```cpp filename=carry.cpp function=round_trip profile=normal_only
void put(int *p) noexcept;
void take(int *p) noexcept;

int round_trip(int *p) noexcept {
    put(p);
    take(p);
    return *p;
}
```

```click
verifying "carry.cpp";

resource cell<T>(p: T*) {
    owns *p;
}

abstract resource held(p: int*);

extern void put(int* p) {
    moves_in cell<int>(p);
    produces held(p);
}

extern void take(int* p) {
    consumes held(p);
    moves_out cell<int>(p);
}

int round_trip(int* p) {
    owns *p;
    ensures result == old(*p);
} by {
    fold(cell<int>(p));
    step_until(call(take, 0).entry);
    step();
    unfold(cell<int>(p));
    have *p == old(*p);
    step_until(function.exit);
}
```

```expect
pass
```
