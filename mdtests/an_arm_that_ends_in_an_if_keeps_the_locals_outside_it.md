# An arm that ends in an `if` keeps the locals outside it

The same five arms point `p` at `y`, which is declared outside the arm and is
still alive when `*p` is read.

```c filename=an_arm_that_ends_in_an_if_keeps_the_locals_outside_it.c
int direct(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &y;
        if (n > 5) {
            return 0;
        }
    }
    return *p;
}

int else_if(int n) {
    int y = 7;
    int* p = &y;
    if (n > 9) {
        n = 1;
    } else if (n > 0) {
        int x = 7;
        p = &y;
        if (n > 5) {
            return 0;
        }
    }
    return *p;
}

int empty(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &y;
        if (n > 5) {
        }
    }
    return *p;
}

int from_switch(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &y;
        switch (n) {
        case 5:
            return 0;
        default:
            if (n > 7) {
                return 0;
            }
        }
    }
    return *p;
}

int from_block(int n) {
    int y = 7;
    int* p = &y;
    if (n > 0) {
        int x = 7;
        p = &y;
        {
            if (n > 5) {
                return 0;
            }
        }
    }
    return *p;
}
```

```click
verifying "an_arm_that_ends_in_an_if_keeps_the_locals_outside_it.c";
int32 direct(int32 n) { ensures result == 7 or result == 0; }
int32 else_if(int32 n) { ensures result == 7 or result == 0; }
int32 empty(int32 n) { ensures result == 7 or result == 0; }
int32 from_switch(int32 n) { ensures result == 7 or result == 0; }
int32 from_block(int32 n) { ensures result == 7 or result == 0; }
```

```expect
pass
```
