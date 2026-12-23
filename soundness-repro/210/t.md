# case

```cpp filename=t.cpp function=caller profile=normal_only
struct Shape { virtual int get() noexcept = 0; };
struct Square : Shape { int* p; int get() noexcept override { return 3; } };
void f(Shape& s, int* p) noexcept { *p = 9; int r = s.get(); }
int caller(Square& q, int* p) noexcept { f(q, p); return p[0]; }
```

```click
verifying "t.cpp";
class Shape { function size(this) -> int32; function ptr(this) -> uint64; }
extern int Shape::get() { ensures size(this) == old(size(this)); ensures ptr(this) == old(ptr(this)); }
class Square : Shape { function size(this) -> int32 { this->p[0] } function ptr(this) -> uint64 { (this->p as uint64) } }
void f(Shape& s, int* p) { owns p[0..1]; ensures p[0] == 9; ensures size(s) == old(size(s)); ensures ptr(s) == old(ptr(s)); }
int Square::get() { }
int caller(Square& q, int* p) { owns q; owns p[0..1]; requires q.p == p; requires p[0] == 1; requires separate(memory(p[0..1]), memory(q)); ensures 0 == 1; }
```

```expect
pass
```
