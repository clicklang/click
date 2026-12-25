# A C++ test does not make a guarded resource written

A reference bound to `*q` reads bytes that `box(q)` does not call written.

```cpp filename=t.cpp function=g profile=normal_only
int g(int *q, int n) noexcept { if (n <= 0) return 0; int &x = *q; int r = x; return r; }
```

```click
verifying "t.cpp";
resource a(p: int32*, n: int32) { if n > 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q, int32 n) { owns a(q, n); ensures result == result; } by { if n > 0 { unfold(a(q, n)); step_until(function.exit); fold(a(q, n)); close(); } else { step_until(function.exit); close(); } }
```

```expect
fail: read of uninitialized storage
```
