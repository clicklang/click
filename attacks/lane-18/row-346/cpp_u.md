# zz_vec_u

```cpp filename=zz_vec_u.cpp function=f profile=normal_only
void f(int* n, int* d, int* slot) noexcept { *n = 2; }
```

```click
verifying "zz_vec_u.cpp";
resource vec(n: int*, d: int*) { owns *n; owns d[0..*n]; }
void f(int* n, int* d, int* slot) {
    owns vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot));
} by { with(vec(n, d)) { step(); } have separate(vec(n, d), memory(*slot)) by close(); step_until(function.exit); close(); }
```

```expect
pass
```
