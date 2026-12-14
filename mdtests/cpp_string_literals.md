# A C++ literal supplies the bytes of its array including its terminator

```cpp filename=lit.cpp function=read_literal profile=normal_only
int read_literal() noexcept {
    const char *p = "o" "k";
    return p[0] + p[1] + p[2] + ""[0];
}
```

```click
verifying "lit.cpp";
int32 read_literal() {
    ensures result == 218;
}
```

```expect
pass
```
