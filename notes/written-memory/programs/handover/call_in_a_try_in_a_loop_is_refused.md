# x

```cpp filename=f.cpp function=f profile=scalar_int32
struct o { int *p; int k; };
void up(o *a) noexcept;
int h(bool t) { if (t) { throw 7; } return 0; }
int f(o *a, int n, bool t) { int c = 0; int i = 0; while (i < n) { try { up(a); h(t); } catch (int e) { c = 1; } i = i + 1; } return 0; }
```

```click
extern void up(struct o* a) { owns *a; }
verifying "f.cpp";
int32 h(bool t) throws int32 { ensures not t; exceptional ensures t; }
int32 f(struct o* a, int32 n, bool t) { owns *a; requires 0 <= n; ensures result == 0; } by { step(); step_until(loop(0).entry); loop { decreases n - i; invariant 0 <= i and i <= n; owns *a; } step_until(function.exit); close(); }
```

```expect
pass
```
