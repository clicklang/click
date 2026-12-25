# A loop body that ends in an `if` keeps the locals outside it

`y` is declared outside the body and is still alive after the loop.

```c filename=a_loop_body_that_ends_in_an_if_keeps_the_locals_outside_it.c
int f(int n) {
    int y = 7;
    int* p = &y;
    for (int i = 0; i < 1; i++) {
        int x = 7;
        p = &y;
        if (n > 5) {
            return 0;
        }
    }
    return *p;
}
```

```click
verifying "a_loop_body_that_ends_in_an_if_keeps_the_locals_outside_it.c";
int32 f(int32 n) { ensures result == 7 or result == 0; }
```

```expect
pass
```
