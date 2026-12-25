# x

```cpp filename=t.cpp function=f profile=normal_only
struct rc { unsigned char c; int x; };
void cp(rc *d) noexcept;
void g(unsigned char *q) noexcept;
void f(rc *d) noexcept { cp(d); g(reinterpret_cast<unsigned char *>(d)); }
```

```click
verifying "t.cpp";

extern void cp(rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(rc* d) { owns *d; }
```

```expect
pass
```
