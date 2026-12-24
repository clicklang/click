# A binder named `result` hides a returned reference

`result` reads what the returned reference refers to, except where a binder
takes the name.

```cpp filename=run.cpp function=g profile=normal_only
int& g(int& n) noexcept { n = 1; return n; }
```

```click
verifying "run.cpp";

int32& g(int32& n) {
    owns n;
    ensures result == 1;
    ensures let result = 2; result == 2;
    ensures forall (result: int32) { result == 5 implies result != 1 };
    ensures (0..4).fold(0, |total, result| { total + result }) == 6;
}
```

```expect
pass
```
