# A C++ overload's address in a requires clause is refused

`&echo(long)` selects one overload of `echo` by its signature. Today it is
accepted only as an argument to a named contract, as in
`ensures One(&echo(long))`. A clause that compares a function pointer
with it is refused, because the name check reads the written signature
as a value name.

```cpp filename=echo.cpp function=pick profile=normal_only
int echo(long x) noexcept { return 1; }
int echo(int x) noexcept { return 2; }
int apply(int (*f)(long) noexcept, long x) noexcept { return f(x); }
int pick() noexcept { return apply(echo, 0L) + echo(0); }
```

```click
verifying "echo.cpp";
int echo(long x) { ensures result == 1; }
int echo(int x) { ensures result == 2; }
contract int One(long x) { ensures result == 1; }
int apply(int (*f)(long), long x) {
    requires f == &echo(long);
    requires One(f);
    ensures result == 1;
}
theorem long_echo_is_one() {
    ensures One(&echo(long)) by { reveal(One(&echo(long))); close(); }
}
int pick() { ensures result == 3; } by { apply(long_echo_is_one()); }
```

```expect
fail: unknown name `echo(long)` in `requires f == &echo(long)`
```
