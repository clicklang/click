# An implicit intro can shadow a parameter while `program::` keeps its type

```c filename=ptr.c
int32 check(uint8 x, uint8* p, uint8* q) { return required(x); }
```

```click
verifying "ptr.c";

function first<T>(x: T, y: T) -> T { x }

theorem witness<T>(x: T, y: T) { ensures x == x; }

extern int32 required(uint8 v) {
    requires forall (x: uint32) { x == x };
    ensures result == 0;
}

int32 check(uint8 x, uint8* p, uint8* q) {
    ensures result == 0;
} by {
    step() by {
        intro() {
            have type_of(first(x + 1, x)) == type(uint32);
            have type_of(first(program::x + 1, program::x)) == type(uint8);
            have type_of((p + x) - q) == type(int64);
            apply(witness(x, x + 1));
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
