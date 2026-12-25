# A write to a by-value record parameter can be the first statement

The function owns its copy of `p`, so writing it cannot change what the views
allow it to read. This holds when the write is the first statement, before
any step has named the copy, and the caller's record is still `old(p)`.

```cpp filename=pair.cpp function=first profile=normal_only
struct Pair {
    int a;
    int b;
};

int first(Pair p, Pair r, const int* q, const int* s) noexcept {
    p.a = 5;
    return r.b;
}
```

```click
verifying "pair.cpp";

int first(Pair p, Pair r, const int* q, const int* s) {
    views q[0..1];
    views s[0..1];
    ensures result == old(r.b);
    ensures q[0] == old(q[0]);
}
```

```expect
pass
```
