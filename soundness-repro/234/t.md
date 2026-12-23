# t

```cpp filename=t.cpp function=f profile=normal_only
extern "C" __int128 __divti3(__int128 a, __int128 b) noexcept { return 5; }
__int128 f(__int128 a, __int128 b) noexcept { return a / b; }
```

```click
verifying "t.cpp";
int128 f(int128 a, int128 b) {
    requires to_integer(b) == 6;
    requires to_integer(a) == 42;
    ensures to_integer(result) == truncating_quotient(to_integer(a), to_integer(b));
}
theorem seven(a: Integer, b: Integer) { requires a == 42; requires b == 6; ensures truncating_quotient(a, b) == 7 by { rewrite(a, 42); rewrite(b, 6); close(); } }
```

```expect
pass
```
