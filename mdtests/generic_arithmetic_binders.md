# Earlier bindings and range items supply independent types

```click
function first<T>(x: T, y: T) -> T { x }

theorem datatype_parameter(x: Option<int32>, n: int32) {
    ensures forall (x: uint8) { type_of(first(x + 1, x)) == type(uint8) } by {
        intro() {
            have type_of(x) == type(uint8);
            have type_of(first(x, x + 1)) == type(uint8);
            have tag(pack(first(x + 1, x))) == type(uint8);
            have type_of(outer.x) == type(Option<int32>);
            close();
        }
    }
    ensures (0..n).all(|x| { x < n }) by {
        intro() {
            have type_of(first(x + 1, x)) == type(int32);
            close();
        }
    }
    ensures type_of(x) == type(Option<int32>);
}

theorem previous(n: uint32) {
    ensures forall (a: Integer) { forall (b: uint32) { b == b } } by {
        intro(n) {
            intro(n) {
                have type_of(first(n + 1, outer.outer.n)) == type(uint32);
                have type_of(first(n + 1, outer.n)) == type(Integer);
                have type_of(outer.n + 1) == type(Integer);
                close();
            }
        }
    }
}

theorem range_items(n: int32, end: uint64) {
    ensures (0..n).all(|k| { type_of(first(k + 1, k)) == type(int32) }) by {
        intro() {
            have type_of(first(k + 1, k)) == type(int32);
            close();
        }
    }
    ensures (0..n).all(|k| { k < n }) by {
        intro(n) {
            have type_of(first(n + 1, outer.n)) == type(int32);
            close();
        }
    }
    ensures (0..1u64).any(|k| { type_of(first(k + 1, k)) == type(uint64) }) by {
        witness(0u64);
        close();
    }
    ensures (0u64..end).all(|k| { k < end }) by {
        intro(z) {
            have type_of(first(z + 1, z)) == type(uint64);
            close();
        }
    }
}
```

```expect
pass
```
