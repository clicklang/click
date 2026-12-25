# zz_dt_out

```cpp filename=zz_dt_out.cpp function=f profile=normal_only
struct Guard { int* p; Guard(int* v) noexcept : p(v) {} ~Guard() noexcept { *p = 2; } };
void f(int* n, int* d, int* slot) noexcept { { Guard g(n); } *n = 2; }
```

```click
verifying "zz_dt_out.cpp";
resource vec(n: int*, d: int*) { owns *n; owns d[0..*n]; }
Guard::Guard(int32* v) { owns *this; ensures this->p == v; }
Guard::~Guard() { owns *this; owns this->p[0..1]; ensures this->p == old(this->p); ensures this->p[0] == 2; }
void f(int* n, int* d, int* slot) {
    owns vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot));
} by { with(vec(n, d)) { step(); step(); step(); have *n == 2 by close();  } have separate(vec(n, d), memory(*slot)) by close(); with(vec(n, d)) { step_until(function.exit); } close(); }
```

```expect
fail: could not establish
```
