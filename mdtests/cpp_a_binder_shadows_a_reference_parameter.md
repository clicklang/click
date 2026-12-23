# A Click binder shadows a reference parameter

A reference parameter's name reads the object it refers to. A quantifier, range
binder, `let`, `match` arm, lambda or fold that binds the same name is nearer, so
the name reads that binder until its body ends. This includes a binder whose
name comes from the goal of `intro()`. After the body the name reads the
referent again.

```cpp filename=set.cpp function=set_seven profile=normal_only
int set_seven(int& v) noexcept {
    v = 7;
    return v;
}
```

```click
verifying "set.cpp";

function first<T>(a: T, b: T) -> T { a }

int set_seven(int32& v) {
    owns v;
    ensures result == 7;
    ensures v == 7;
    ensures forall (v: uint8) { type_of(first(v + 1, v)) == type(uint8) } by {
        step_until(function.exit);
        intro() {
            have type_of(first(v, v + 1)) == type(uint8);
            have tag(pack(first(v + 1, v))) == type(uint8);
            have type_of(outer.v) == type(int32*);
            close();
        }
    }
    ensures forall (n: Integer) { n == n } by {
        step_until(function.exit);
        intro() {
            have type_of(first(v + 1, v)) == type(int32);
            have type_of(first(v + 1, n)) == type(Integer);
            close();
        }
    }
    ensures forall (v: int32) { v == 9 implies v != 7 };
    ensures (0..3).all(|v| { v < 3 });
    ensures (let v: int32 = 5; v) == 5;
    ensures (match Option<int32>::Some(5) { Option::Some(v) => v, Option::None => 1, }) == 5;
    ensures (|v: int32| -> int32 { v })(5) == 5;
    ensures (0..3).fold(9, |s, v| { v }) == 2;
    ensures (let v: int32 = 5; v) == 5 and v == 7;
}
```

```expect
pass
```
