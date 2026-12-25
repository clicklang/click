# A first write to a by-value record parameter changes the copy

The write changes the copy, so the function returns 5 and not the value the
caller passed.

```cpp filename=pair.cpp function=first profile=normal_only
struct Pair {
    int a;
    int b;
};

int first(Pair p, Pair r, const int* q, const int* s) noexcept {
    p.a = 5;
    return p.a;
}
```

```click
verifying "pair.cpp";

int first(Pair p, Pair r, const int* q, const int* s) {
    views q[0..1];
    views s[0..1];
    ensures result == old(p.a);
    ensures q[0] == old(q[0]);
}
```

```expect
fail: goal: 5 == old(p.a)
```
