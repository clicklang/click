# x

```cpp filename=t.cpp function=f profile=normal_only
struct rc { unsigned char c; int x; };
void cp(rc *d) noexcept;
int f(rc *d) noexcept { cp(d); return d->x; }
```

```click
verifying "t.cpp";

extern void cp(rc* d) { owns *d; }
int32 f(rc* d) { owns *d; ensures result == result; }
```

```expect
pass
```
