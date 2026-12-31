# A contract does not read a global matrix with the shape of a static

The statics of the block have other types than the global `s` and `m`. In the
contract the names mean the globals.

```c filename=a_contract_does_not_read_a_global_matrix_with_the_shape_of_a_static_rejected.c
struct pair {
    int a;
    int b;
};

struct rev {
    int b;
    int a;
};

struct rev s;
int m[2][4];

int f(void) {
    {
        static struct pair s;
        static int m[4][2];
    }
    s.a = 7;
    s.b = 9;
    m[1][0] = 5;
    m[0][2] = 6;
    return 0;
}
```

```click
verifying "a_contract_does_not_read_a_global_matrix_with_the_shape_of_a_static_rejected.c";

int32 f() {
    owns s;
    owns m[0..8];
    ensures m[1][0] == 6;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
