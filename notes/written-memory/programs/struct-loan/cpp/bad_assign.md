# x

```cpp filename=t.cpp function=f profile=normal_only
struct rc { unsigned char c; int x; };
void f(unsigned char *o, rc *d, rc *s) noexcept { *d = *s; }
```

```click
verifying "t.cpp";

void f(uint8* o, rc* d, rc* s) { owns o[0..8]; views *s; requires o == (d as (uint8*)); requires aligned(d, 4); }
```

```expect
pass
```
