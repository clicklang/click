# A nested finish owns the same contract whichever sibling continues

```c filename=id.c
int joined(int x, int y) { return x; }
int single(int x, int y) { return x; }
int implicit(int x, int y) { return x; }
```

```click
verifying "id.c";

int32 joined(int32 x, int32 y) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 {
        if y == 2 { finish(); close(); close(); } else {}
    } else {}
    close();
    close();
}

int32 single(int32 x, int32 y) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 {
        if y == 2 { finish(); close(); close(); } else {}
    } else { finish(); close(); close(); }
    have x == 1;
    have y != 2;
    close();
    close();
}

int32 implicit(int32 x, int32 y) {
    requires x > 0;
    ensures result == x;
    ensures result > 0;
} by {
    step();
    if x == 1 ensuring { fact result == x; } then {
        if y == 2 { finish(); } else {}
    } else {}
    close();
    close();
}
```

```expect
pass
```
