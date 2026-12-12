# A conditional local read retains its initialization condition

```c filename=initialized.c
int32 skipped(int32 i, int32 flag) {
    int32 a[2];
    a[0] = 7;
    return flag ? a[i] : 0;
}

int32 selected(int32 i, int32 flag) {
    int32 a[2];
    a[0] = 7;
    return flag ? a[i] : 0;
}
```

```click
verifying "initialized.c";

int32 skipped(int32 i, int32 flag) {
    requires i == 1;
    requires flag == 0;
    ensures result == 0;
} by {
    step();
    step();
    step() {
        requires flag != 0 implies 0 <= i and i < 2 by close();
        requires flag != 0 implies defined(a[i]) by close();
    }
    close();
}

int32 selected(int32 i, int32 flag) {
    requires i == 0;
    requires flag != 0;
    ensures result == 7;
} by {
    step();
    step();
    step() {
        requires flag != 0 implies 0 <= i and i < 2 by close();
        requires flag != 0 implies defined(a[i]) by close();
    }
    close();
}
```

```expect
pass
```
