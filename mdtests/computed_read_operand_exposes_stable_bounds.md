# A computed read used in arithmetic keeps its guarded bounds

The same requirements are available when the conditional selects the read and
when it skips the read and its subscript would overflow.

```c filename=computed_read_operand_exposes_stable_bounds.c
int32 skipped(int32* p, int32 n, int32 i, int32 flag) {
    return (flag ? p[i + 1] : 0) + 1;
}

int32 selected(int32* p, int32 n, int32 i, int32 flag) {
    return (flag ? p[i + 1] : 0) + 1;
}
```

```click
verifying "computed_read_operand_exposes_stable_bounds.c";

int32 skipped(int32* p, int32 n, int32 i, int32 flag) {
    views p[0..n];
    requires i == 2147483647;
    requires flag == 0;
    ensures result == 1;
} by {
    step() {
        requires flag != 0 implies defined(i + 1) by close();
        requires flag != 0 implies 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by close();
        requires defined((if flag != 0 { p[((i + 1) as int32)] } else { 0 }) + 1) by close();
    }
    close();
}

int32 selected(int32* p, int32 n, int32 i, int32 flag) {
    views p[0..n];
    requires i == 0;
    requires 1 < n;
    requires flag != 0;
    requires defined((if flag != 0 { p[((i + 1) as int32)] } else { 0 }) + 1);
    ensures true;
} by {
    step() {
        requires flag != 0 implies defined(i + 1) by close();
        requires flag != 0 implies 0 <= ((i + 1) as int32) and ((i + 1) as int32) < n by close();
        requires defined((if flag != 0 { p[((i + 1) as int32)] } else { 0 }) + 1) by close();
    }
    close();
}
```

```expect
pass
```
