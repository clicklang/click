# Both decided paths use the same guarded addition obligation

```c filename=choose.c
int32 when_taken(int32 flag, int32 x) { return flag ? x + 1 : 0; }
int32 when_skipped(int32 flag, int32 x) { return flag ? x + 1 : 0; }
int32 skip_and(int32 flag, int32 x) { return flag && x + 1; }
int32 skip_or(int32 flag, int32 x) { return flag || x + 1; }
```

```click
verifying "choose.c";

int32 when_taken(int32 flag, int32 x) {
    requires flag != 0;
    requires x < 2147483647;
    ensures result == x + 1;
} by {
    step() {
        requires flag != 0 implies defined(x + 1) by close();
    }
    close();
}

int32 when_skipped(int32 flag, int32 x) {
    requires flag == 0;
    requires x == 2147483647;
    ensures result == 0;
} by {
    step() {
        requires flag != 0 implies defined(x + 1) by close();
    }
    close();
}
int32 skip_and(int32 flag, int32 x) {
    requires flag == 0;
    requires x == 2147483647;
    ensures result == 0;
} by {
    step() {
        requires flag != 0 implies defined(x + 1) by close();
    }
    close();
}

int32 skip_or(int32 flag, int32 x) {
    requires flag == 1;
    requires x == 2147483647;
    ensures result == 1;
} by {
    step() {
        requires flag == 0 implies defined(x + 1) by close();
    }
    close();
}

```

```expect
pass
```
