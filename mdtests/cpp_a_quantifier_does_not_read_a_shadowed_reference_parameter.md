# A quantifier does not read a shadowed reference parameter

The last claim says that every `int32` is `7`. Its `v` is the quantified
variable, not the reference parameter, whose referent does hold `7`.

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
    ensures forall (v: int32) { v == 7 };
}
```

```expect
fail: ensures forall (v: int32) { v == 7 }
```
