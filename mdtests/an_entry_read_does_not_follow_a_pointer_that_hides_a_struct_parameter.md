# An entry read does not follow a pointer that hides a struct parameter

The block declares a pointer `y` to `z`. `old(y.b)` is the field of the struct
parameter `y`, which is 7, not the field of `z`, which is 3.

```c filename=hidden_struct.c
struct pair {
    int a;
    int b;
};

struct pair z;

int f(struct pair y, int k) {
    if (k == 1) {
        struct pair *y;
        y = &z;
        k = 4;
        return k;
    }
    return 0;
}
```

```click
verifying "hidden_struct.c";

int32 f(struct pair y, int32 k) {
    views z;
    requires z.b == 3 and y.b == 7 and k == 1;
    ensures result == 4;
} by {
    step();
    step();
    step();
    step();
    have old(y.b) == 3 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `old(y->b) == 3`
```
