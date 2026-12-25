# x

```cpp filename=t.cpp function=f profile=normal_only
struct rc { unsigned char c; int x; };
void cp(rc &d) noexcept;
void f(unsigned char *o, rc *d) noexcept { cp(*d); }
```

```click
verifying "t.cpp";

extern void cp(rc& d) { owns d; }
void f(uint8* o, rc* d) { owns o[0..8]; requires o == (d as (uint8*)); requires aligned(d, 4); }
```

```expect
pass
```
