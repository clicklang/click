# A C++ `sizeof` of 2 GiB or more is its size

```cpp filename=a.cpp function=f profile=normal_only
struct B { int x; unsigned char z[1100000000]; unsigned char y[1100000000]; int w; };
unsigned long f(B* b) noexcept { return sizeof(B); }
```

```click
verifying "a.cpp";
unsigned long f(B* b) {
    ensures result == sizeof(B);
    ensures sizeof(B) == 2200000008u64;
}
```

```expect
pass
```
