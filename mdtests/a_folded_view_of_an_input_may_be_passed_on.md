# A folded view of an input may be passed on

`f` receives `*src` as a view, so nothing it owns can change the cell while
`access` is folded. `g` owns `*src` and lends it to `f`, so it still knows the
value afterwards.

```c filename=a_folded_view_of_an_input_may_be_passed_on.c
int copy(int *dst, int *src) {
    *dst = *src;
    return *dst;
}

int f(int *dst, int *src) {
    return copy(dst, src);
}

int g(int *dst, int *src) {
    *src = 3;
    return f(dst, src);
}
```

```click
resource access(dst: int32*, src: int32*) {
    owns *dst;
    views *src;
}

verifying "a_folded_view_of_an_input_may_be_passed_on.c";

int32 copy(int32* dst, int32* src) {
    owns access(dst, src);
} by {
    unfold(access(dst, src));
    step();
    step();
    fold(access(dst, src));
    close();
}

int32 f(int32* dst, int32* src) {
    owns *dst;
    views *src;
} by {
    fold(access(dst, src));
    step();
    step();
    unfold(access(dst, src));
    close();
}

int32 g(int32* dst, int32* src) {
    owns *dst;
    owns *src;
    ensures *src == 3;
} by {
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
