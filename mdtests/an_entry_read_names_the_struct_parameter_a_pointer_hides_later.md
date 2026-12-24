# An entry read names the struct parameter a pointer hides later

Inside the block `y->b` is a field of `z` and `old(y.b)` the field of the
struct parameter.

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
    have y->b == 3 by close();
    have old(y.b) == 7 by close();
    have at(statement(0).entry, y.b) == 7 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
