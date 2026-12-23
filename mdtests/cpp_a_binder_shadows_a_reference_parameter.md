# A Click binder shadows a reference parameter

A reference parameter's name reads the object it refers to. A quantifier, range
binder, `let`, `match` arm, lambda or fold that binds the same name is nearer, so
the name reads that binder until its body ends. After the body it reads the
referent again.

```cpp filename=set.cpp function=set_seven profile=normal_only
int set_seven(int& v) noexcept {
    v = 7;
    return v;
}
```

```click
verifying "set.cpp";

int set_seven(int32& v) {
    owns v;
    ensures result == 7;
    ensures v == 7;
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
