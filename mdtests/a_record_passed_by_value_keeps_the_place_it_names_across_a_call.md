# A record passed by value keeps the place it names across a call

`fill` takes a record whose copy constructor is opaque, so its parameter is
an object of its own. The memory `fill` hands back is named by a pointer in
that object. The call writes only that memory, so afterwards the pointer
still names `obj`, and the caller's own record is unchanged.

```cpp filename=run.cpp function=probe profile=normal_only
# 1 "view.h" 1 3
struct View {
    int *p;
    int n;
    constexpr View(int *a, int b) noexcept : p(a), n(b) {}
    constexpr View(const View&) noexcept = default;
};
# 9 "run.cpp" 2

void fill(View d) noexcept;

int probe() noexcept {
    int obj;
    View d(&obj, 7);
    fill(d);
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

extern void fill(View d) {
    consumes uninitialized(d.p[0..1]);
    produces d.p[0..1];
    ensures d.p[0] == 1;
}

int32 probe() {
    ensures result == 1;
} by {
    step_until(call(fill, 0).entry);
    step();
    have d.p == &obj by { close(); }
    have d.n == 7 by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
