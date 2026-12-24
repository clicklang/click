# Each introduced variable supplies its type in the step proof

```c filename=check.c
int32 check(uint8 x) { return required(x); }
```

```click
verifying "check.c";

function first<T>(x: T, y: T) -> T { x }

function choose<T>(x: T, y: Option<T>) -> T { x }

predicate reflects<T>(x: T, y: T) { x == x }

theorem witness<T>(x: T, y: T) { ensures x == x; }

extern int32 required(uint8 x) {
    requires forall (k: uint8) { forall (n: Integer) { k == k } };
    ensures result == 0;
}

int32 check(uint8 x) {
    ensures result == 0;
} by {
    step() by {
        intro() {
            intro() {
                have type_of(first(x + 1, k)) == type(uint8);
                have type_of(first(n, x + 1)) == type(Integer);
                have type_of(let z = k; first(z + 1, z)) == type(uint8);
                have type_of(let z = n; first(x + 1, z)) == type(Integer);
                have type_of(Option::Some(x)) == type(Option<uint8>);
                have type_of(choose(k + 1, Option::Some(k))) == type(uint8);
                have type_of(let total = n + 1; total) == type(Integer);
                have type_of(first(n + 1, x + 1)) == type(Integer);
                have tag(pack(n + 1)) == type(Integer);
                have tag(pack(first(k, x + 1))) == type(uint8);
                apply(witness(k + 1, first(k, k)));
                apply(witness(n, x + 1));
                reveal(first(x + 1, k));
                have first(x + 1, k) == (x + 1 : uint8);
                have reflects(k + 1, k) by {
                    reveal(reflects(k + 1, k));
                    close();
                }
                close();
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
