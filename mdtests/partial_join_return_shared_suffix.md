# Successive partial joins on one returned state

Each private arm proves both claims. The remaining alternatives rejoin
before the next split and share the final proof.

```c filename=id.c
int id(int x, int y) { return x; }
```

```click
verifying "id.c";

int32 id(int32 x, int32 y) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 {
        if y == 2 {
            finish();
            close();
            close();
        } else {
            have x != 1 or y != 2;
        }
    } else {
        have x != 1 or y != 2;
    }
    have x != 1 or y != 2;
    if x == 2 {
        if y == 3 {
            finish();
            close();
            close();
        } else {}
    } else {}
    have result == x by close();
    close();
    close();
}
```

```expect
pass
```
