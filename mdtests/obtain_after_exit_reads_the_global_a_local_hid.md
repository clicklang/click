# `obtain` after the exit reads the global a local hid

The step is read once for each object `s` can mean, and binds `k` once.

```c filename=obtain_after_exit.c
struct pair { int a; int b; };
struct rev { int b; int a; };
struct pair s;
int f(void) {
    struct rev s;
    s.a = 1;
    s.b = 2;
    return 1;
}
```

```click
verifying "obtain_after_exit.c";

int32 f() {
    owns s;
    requires s.b == 9;
    ensures s.b == 9;
} by {
    step_until(function.exit);
    have exists (k: int32) { k == s.b } by {
        witness(s.b);
        close();
    }
    let k = obtain(exists (k: int32) { k == s.b });
    have k == 9;
    close();
}
```

```expect
pass
```
