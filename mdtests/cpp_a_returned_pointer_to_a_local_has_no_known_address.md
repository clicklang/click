# A returned C++ pointer to a local has no known address

The local ends with the call, so its address has no value, as in C. The
import refuses the direct `return &x;`, which Clang warns about.

```cpp filename=t.cpp function=g profile=normal_only
int* g() noexcept {
    int x = 1;
    int* p = &x;
    return p;
}
```

```click
verifying "t.cpp";

int32* g() { ensures result != 0; }
```

```expect
fail: `ensures result != 0` failed
```
