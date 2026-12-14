# A C++ string literal cannot be read past its terminator

```cpp filename=lit.cpp function=read_literal profile=normal_only
int read_literal() noexcept {
    const char* p = "x"; return p[2];
}
```

```click
verifying "lit.cpp";
int32 read_literal() {
    ensures result == 0;
}
```

```expect
fail: missing resource fact
```
