# Memory handed back through a record passed by value keeps no earlier value

`take` left 7 in `obj` and kept the memory. `give` hands it back and says
nothing of what it holds now.

```cpp filename=run.cpp function=probe profile=normal_only
# 1 "view.h" 1 3
struct View {
    int *p;
    int n;
    constexpr View(int *a, int b) noexcept : p(a), n(b) {}
    constexpr View(const View&) noexcept = default;
};
# 9 "run.cpp" 2

void take(int *q) noexcept;
void give(View d) noexcept;

int probe() noexcept {
    int obj = 1;
    take(&obj);
    View d(&obj, 7);
    give(d);
    return obj;
}
```

```click
verifying "run.cpp";

extern View::View(int32* a, int32 b) {
    consumes uninitialized(this[0..1]);
    produces this[0..1];
    ensures this->p == a;
    ensures this->n == b;
}

extern View::View(const View& o) {
    consumes uninitialized(this[0..1]);
    views o;
    produces this[0..1];
    ensures this->p == old(o.p);
    ensures this->n == old(o.n);
}

extern void take(int32* q) {
    consumes q[0..1];
    ensures *q == 7;
}

extern void give(View d) {
    produces d.p[0..1];
}

int32 probe() {
    ensures result == 7;
}
```

```expect
fail: `ensures result == 7` failed
```
