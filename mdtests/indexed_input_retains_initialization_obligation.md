# Indexed reads of partly initialized input storage

```c filename=partly_initialized.c
int32 read_written(int32* p, int32 i) {
    p[0] = 7;
    return p[i];
}

int32 skip_unwritten(int32* p, int32 i, int32 flag) {
    p[0] = 7;
    return flag ? p[i] : 0;
}
```

```click
verifying "partly_initialized.c";

int32 read_written(int32* p, int32 i) {
    owns uninitialized(p[0..2]);
    requires i == 0;
    ensures result == 7;
} by {
    step();
    step() {
        requires 0 <= i and i < 2 by { rewrite(i, 0); close(); }
        requires defined(p[i]) by close();
    }
    close();
}

int32 skip_unwritten(int32* p, int32 i, int32 flag) {
    owns uninitialized(p[0..2]);
    requires i == 1;
    requires flag == 0;
    ensures result == 0;
} by {
    step();
    step() {
        requires flag != 0 implies 0 <= i and i < 2 by close();
        requires flag != 0 implies defined(p[i]) by close();
    }
    close();
}
```

```expect
pass
```
