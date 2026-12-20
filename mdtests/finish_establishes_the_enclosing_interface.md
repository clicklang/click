# An inner finish proves the active interface

The final proof needs 0. The outer arm owes 1, while the inner join
requires 2 only from the paths that reach it.

```c filename=nested.c
int id(int x, int y) { return x; }
```

```click
verifying "nested.c";

int32 id(int32 x, int32 y) {
    ensures exists (i: int32) { i == 0 };
} by {
    step();
    if x == 0 ensuring { fact exists (j: int32) { j == 1 }; } then {
        if y == 0 ensuring { fact exists (k: int32) { k == 2 }; } then {
            finish();
            witness(1);
        } else {
            witness(2);
        }
        have y != 0;
        witness(1);
    } else {
        witness(1);
    }
    witness(0);
}
```

```expect
pass
```
