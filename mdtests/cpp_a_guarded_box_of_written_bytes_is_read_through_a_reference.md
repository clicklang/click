# A guarded box of written bytes is read through a C++ reference

The control for
`mdtests/cpp_a_test_does_not_make_a_guarded_resource_written.md`.

```cpp filename=t.cpp function=g profile=normal_only
int g(int *q, int n) noexcept { if (n <= 0) return 0; int &x = *q; int r = x; return r; }
```

```click
verifying "t.cpp";
resource a(p: int32*, n: int32) { if n > 0 { owns p[0..1]; } }
int32 g(int32* q, int32 n) { owns a(q, n); ensures result == result; } by { if n > 0 { unfold(a(q, n)); step_until(function.exit); fold(a(q, n)); close(); } else { step_until(function.exit); close(); } }
```

```expect
pass
```
