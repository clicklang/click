# Nested conditionals keep both guards on an arithmetic requirement

```c filename=select.c
int32 select_first(int32 outer, int32 inner, int32 x) {
    return outer ? (inner ? x + 1 : 0) : 0;
}
int32 select_other(int32 outer, int32 inner, int32 x) {
    return outer ? (inner ? x + 1 : 0) : 0;
}
```

```click
verifying "select.c";

int32 select_first(int32 outer, int32 inner, int32 x) {
    requires outer == 0;
    requires x == 2147483647;
    ensures result == 0;
} by {
    step() {
        requires outer != 0 implies (inner != 0 implies defined(x + 1)) by close();
    }
    close();
}

int32 select_other(int32 outer, int32 inner, int32 x) {
    requires outer != 0;
    requires inner == 0;
    requires x == 2147483647;
    ensures true;
} by {
    step() {
        requires outer != 0 implies (inner != 0 implies defined(x + 1)) by close();
    }
    close();
}
```

```expect
pass
```
