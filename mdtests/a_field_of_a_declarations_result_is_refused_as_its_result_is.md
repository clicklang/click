# A field of a declaration's result is refused as its result is

`statement(0)` is the declaration `struct pair r = make(x);`, not the call
inside it, so it records no result at its exit; the call's result is
`statement(0).call(make, 0).result`. A field read through
`statement(0).result` is refused for the same reason the result itself is.

```c filename=by_value_result.c
struct pair { uint32 a; uint32 b; };

struct pair make(uint32 x) {
    struct pair q;
    q.a = x;
    q.b = 2;
    return q;
}

uint32 caller(uint32 x) {
    struct pair r = make(x);
    return r.a;
}
```

```click
verifying "by_value_result.c";

struct pair make(uint32 x) {
    ensures result.a == x;
}

uint32 caller(uint32 x) {
    ensures result == statement(0).result.a;
}
```

```expect
fail: `statement(0).result` has no recorded non-void result at this region's exit
```
