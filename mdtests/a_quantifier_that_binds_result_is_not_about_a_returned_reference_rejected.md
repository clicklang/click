# A quantifier that binds `result` hides a returned reference

The clause says that every `int32` is 1.

```cpp filename=run.cpp function=g profile=normal_only
int& g(int& n) noexcept { n = 1; return n; }
```

```click
verifying "run.cpp";

int32& g(int32& n) {
    owns n;
    ensures forall (result: int32) { result == 1 };
}
```

```expect
fail: `ensures forall (result: int32) { result == 1 }` failed
```
