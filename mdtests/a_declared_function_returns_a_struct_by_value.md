# A declared function returns a struct by value

`make` has a declaration and an `extern` contract, and no body. Its result is an
object of the declared struct's layout: each call returns its own.

```c filename=a_declared_function_returns_a_struct_by_value.c
struct pair { int32 x; int32 y; };

struct pair make(int32 a);

int32 initialized() {
    struct pair p = make(3);
    return p.x;
}

int32 assigned() {
    struct pair p = make(3);
    struct pair q = make(4);
    p = make(p.x + 2);
    return p.x * 10 + q.x;
}
```

```click
verifying "a_declared_function_returns_a_struct_by_value.c";

extern struct pair make(int32 a) {
    ensures result.x == a;
}

int32 initialized() {
    ensures result == 3;
}

int32 assigned() {
    ensures result == 54;
}
```

```expect
pass
```
